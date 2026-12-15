import { bounded_evaluation, definitely_positive, remember_root_bounds } from './model_bounds'
import { rational_to_decimal_text } from './model_numbers'
import { Arith, Bool, Context, Expr, init, Model, Tactic, Z3HighLevel, Z3LowLevel } from "z3-solver"
import { match_s, S, spv, clause, s_to_string, default_clause } from "./s"
import { constraints_to_smtlib_lines, eliminate_state_variable_index, enrich_constraints, parse_s, real_expr_to_smtlib, translate, TruthTable, variables_in_constraints, state_index_id, translate_constraint, translate_real_expr, free_variables_in_constraint_or_real_expr as free_sentence_variables_in_constraint_or_real_expr, LetterSet, free_real_variables_in_constraint_or_real_expr, VariableLists, div0_conditions_in_constraint_or_real_expr, guard_div0_conditions_in_constraint, checked_integer_exponent, real_variable_id } from "./pr_sat"
import { ConstraintOrRealExpr, PrSat } from "./types"
import { build_solver_plan, type AttemptAccept, type ModelLift, type SolverStrategy } from './solver_inputs'
import { as_array, assert, assert_exists, assert_result, fallthrough, Res, sleep } from "./utils"

type RealExpr = PrSat['RealExpr']
type Constraint = PrSat['Constraint']

// Set by vite.config.ts in the page's build; absent in the unit tests.
declare const __Z3_ASSET_VERSION__: string | undefined

export const init_z3 = async (): Promise<Z3HighLevel & Z3LowLevel> => {
    // The page loads z3-built.js under a content hash (see vite.config.ts).
    // Ask for z3-built.wasm under the same one, so both can be cached.
    const version = typeof __Z3_ASSET_VERSION__ === 'string' ? __Z3_ASSET_VERSION__ : undefined
    const z3_interface = await init(version === undefined ? {} : { locateFile: (file: string, directory: string) => `${directory}${file}?v=${version}` })
    return z3_interface
}

// ---------- interrupting Z3 safely ----------
// An interrupt that reaches Z3 while nothing is running (or just after a call
// has finished) is kept, and every later `simplify` then returns its input
// unchanged, without an error, until the next solver check clears it. So every
// interrupt in this file goes through `interrupt_z3`, and exact arithmetic
// goes through `exact_simplify`, which clears a pending interrupt first and
// refuses a result that an interrupt may have cut short.
type InterruptState = { pending: boolean }
const interrupt_states = new WeakMap<object, InterruptState>()
const interrupt_state = (ctx: object): InterruptState => {
  let state = interrupt_states.get(ctx)
  if (state === undefined) {
    state = { pending: false }
    interrupt_states.set(ctx, state)
  }
  return state
}

const interrupt_z3 = (ctx: { interrupt(): void }): void => {
  interrupt_state(ctx).pending = true
  try {
    ctx.interrupt()
  } catch (error) {
    console.error('Unable to interrupt Z3', error)
  }
}

/** Thrown in place of a result that Z3 was interrupted while computing. */
export class Z3Interrupted extends Error {
  constructor() {
    super('Z3 was interrupted')
  }
}

// True for Z3Interrupted and for what a synchronous Z3 call (`model.eval`)
// throws when an interrupt is pending: an error that says "canceled".
const is_interruption = (ctx: object, error: unknown): boolean =>
  error instanceof Z3Interrupted
  || (interrupt_state(ctx).pending && /cancel|interrupt/i.test(String((error as { message?: unknown } | null | undefined)?.message ?? error)))

// Wraps one asynchronous Z3 call, so that whoever runs it can stop waiting.
type Z3CallGuard = <T>(call: () => Promise<T>) => Promise<T>
const unguarded: Z3CallGuard = (call) => call()

const clear_pending_interrupt = async <CtxKey extends string>(ctx: Context<CtxKey>, guard: Z3CallGuard = unguarded): Promise<void> => {
  const state = interrupt_state(ctx)
  while (state.pending) {
    state.pending = false
    // Any solver check, even an empty one, clears the interrupt.
    const solver = new ctx.Solver('QF_LRA')
    // If the guard stops waiting, the check may still be running: the solver
    // is then left to z3-solver's finalizer (or goes with the instance).
    await guard(() => solver.check())
    try {
      solver.release()
    } catch (error) {
      console.error('Unable to release the Z3 solver', error)
    }
  }
}

const exact_simplify = async <CtxKey extends string>(ctx: Context<CtxKey>, expr: Expr<CtxKey>, guard: Z3CallGuard = unguarded): Promise<Expr<CtxKey>> => {
  const state = interrupt_state(ctx)
  if (state.pending) {
    await clear_pending_interrupt(ctx, guard)
  }
  const result = await guard(() => ctx.simplify(expr))
  if (state.pending) {
    throw new Z3Interrupted()
  }
  return result
}

// const model_to_state_values = async <CtxKey extends string>(ctx: Context<CtxKey>, model: Model<CtxKey>): Promise<Record<number, number>> => {
//   const values_map: Record<number, number> = {}
//   const { simplify } = ctx
//   for (const decl of model.decls()) {
//     if (decl.arity() !== 0) {
//       // throw new Error(`model includes a function declaration with arity not equal to zero!\nname: ${decl.name()}`)
//       continue
//     }
//     const name = decl.name().toString()
//     if (name.length < 3) {
//       throw new Error(`Expected model entry name to be of length at least 3!\nname: ${name.length}`)
//     }
//     const index_str = name.substring(2)
//     const index = parseInt(index_str)
//     if (isNaN(index)) {
//       throw new Error(`Expected model entry name to be of the form s_<number>!\nname: ${name}`)
//     }

//     const value_expr = await simplify(model.eval(decl.call()))
//     const parsed_s = parse_s(value_expr.sexpr())
//     const value = parse_and_evaluate(parsed_s)
//     values_map[index] = value
//   }

//   const values: number[] = []
//   for (let i = 0; i < Object.keys(values_map).length; i++) {
//     values.push(values_map[i])
//   }
//   return values
// }

// `value` is a double and can be inexact. `source` holds Z3's exact digits and
// is present whenever `value` cannot represent the number exactly. Likewise
// `coefficient_sources` holds exact polynomial coefficients when needed.
export type ModelAssignmentOutput =
  | { tag: 'literal', value: number, source?: string }
  | { tag: 'negative', inner: ModelAssignmentOutput }
  | { tag: 'rational', numerator: ModelAssignmentOutput, denominator: ModelAssignmentOutput }
  | { tag: 'root-obj', index: number, a: ModelAssignmentOutput, b: ModelAssignmentOutput, c: ModelAssignmentOutput }
  | { tag: 'generic-root-obj', index: number, degree: number, coefficients: number[], coefficient_sources?: string[], decimal?: string }
  | { tag: 'unknown', s: S }

export const literal_text = (literal: { value: number, source?: string }): string =>
  literal.source ?? literal.value.toString()

// Exact integer coefficients of a root-obj polynomial, highest degree first.
export const exact_coefficients = (output: { coefficients: number[], coefficient_sources?: string[] }): bigint[] =>
  output.coefficient_sources !== undefined
    ? output.coefficient_sources.map((c) => BigInt(c))
    : output.coefficients.map((c) => BigInt(c))

export type FancyEvaluatorOutput =
  | { tag: 'undeclared-vars', variables: VariableLists }
  | { tag: 'div0' }
  | { tag: 'result', result: ModelAssignmentOutput }
  | { tag: 'approximation', decimal: string }
  // `undefined_terms` is set when some term of the constraint is undefined in
  // the model (a zero denominator), which is what decided or affected `result`.
  | { tag: 'bool-result', result: boolean, undefined_terms?: true }
  // The exact value is not known: Z3 ran out of time, left the expression
  // undecided, or is no longer there. Never shown as false or as a number;
  // `message` completes the sentence "This ...".
  | { tag: 'not-evaluated', reason: 'timeout' | 'undecided' | 'unavailable', message: string }

/** The most time one Evaluate-model row may take, in milliseconds. */
export const EVALUATE_LIMIT_MS = 2000

export type EvaluateOptions = {
  /** The most time to spend, in milliseconds (default EVALUATE_LIMIT_MS). */
  limit_ms?: number
  /** Return a value Z3 left unevaluated as an `unknown` result, not as `not-evaluated`. */
  keep_unevaluated?: boolean
  /** Lets the caller stop waiting for a Z3 call that does not return. */
  guard?: Z3CallGuard
  /** Supplies exact isolating intervals for displaying algebraic numbers. */
  api?: Z3LowLevel['Z3']
}

const seconds_text = (ms: number): string => {
  const seconds = ms / 1000
  const text = Number.isInteger(seconds) ? seconds.toString() : seconds.toFixed(1)
  return `${text} ${text === '1' ? 'second' : 'seconds'}`
}

export const not_evaluated = (reason: 'timeout' | 'undecided' | 'unavailable', limit_ms: number = EVALUATE_LIMIT_MS): FancyEvaluatorOutput => {
  const message = reason === 'timeout' ? `could not be evaluated exactly within ${seconds_text(limit_ms)}`
    : reason === 'undecided' ? 'could not be evaluated exactly (Z3 left it undecided)'
    : 'could not be evaluated (the solver is busy or was restarted; press Find Model again)'
  return { tag: 'not-evaluated', reason, message }
}

// Values read from a model, kept so that each is read (or worked out) once.
type ModelValues = { constants: Map<string, unknown>, last_state: Map<number, unknown> }
const model_values = new WeakMap<object, ModelValues>()
const values_of_model = (model: object): ModelValues => {
  let values = model_values.get(model)
  if (values === undefined) {
    values = { constants: new Map(), last_state: new Map() }
    model_values.set(model, values)
  }
  return values
}

const real_expr_mentions_state = (expr: RealExpr, index: number): boolean => {
  const sub = (e: RealExpr): boolean => real_expr_mentions_state(e, index)
  if (expr.tag === 'state_variable_sum') {
    return expr.indices.includes(index)
  } else if (expr.tag === 'literal' || expr.tag === 'variable' || expr.tag === 'probability' || expr.tag === 'given_probability') {
    return false
  } else if (expr.tag === 'negative') {
    return sub(expr.expr)
  } else if (expr.tag === 'plus' || expr.tag === 'minus' || expr.tag === 'multiply') {
    return sub(expr.left) || sub(expr.right)
  } else if (expr.tag === 'divide') {
    return sub(expr.numerator) || sub(expr.denominator)
  } else if (expr.tag === 'power') {
    return sub(expr.base) || sub(expr.exponent)
  } else {
    return fallthrough('real_expr_mentions_state', expr)
  }
}

const constraint_mentions_state = (c: Constraint, index: number): boolean => {
  if (c.tag === 'negation') {
    return constraint_mentions_state(c.constraint, index)
  } else if (c.tag === 'conjunction' || c.tag === 'disjunction' || c.tag === 'conditional' || c.tag === 'biconditional') {
    return constraint_mentions_state(c.left, index) || constraint_mentions_state(c.right, index)
  } else {
    return real_expr_mentions_state(c.left, index) || real_expr_mentions_state(c.right, index)
  }
}

// The given Solver should already have all the other variables inside it declared but if not I will CRY.
//
// The model's values are put into the expression and Z3 simplifies the result
// in its worker thread, where it can be interrupted. (`model.eval` would do the
// same exact arithmetic on the calling thread, with no limit: for irrational
// values that froze the page for minutes.) The answer is `not-evaluated` when
// the time runs out or Z3 leaves the expression undecided.
export const fancy_evaluate_constraint_or_real_expr = async <CtxKey extends string>(
  ctx: Context<CtxKey>,
  model: Model<CtxKey>,
  tt: TruthTable,
  c_or_re: ConstraintOrRealExpr,
  state_values?: StateValues<CtxKey>,
  options?: EvaluateOptions,
): Promise<FancyEvaluatorOutput> => {
  const free_sentence_vars = free_sentence_variables_in_constraint_or_real_expr(c_or_re, new LetterSet(), new LetterSet([...tt.letters()]))
  const free_real_vars = free_real_variables_in_constraint_or_real_expr(c_or_re, new Set<string>())
  for (const declared of tt.variables.real) {
    free_real_vars.delete(declared)
  }

  if (!free_sentence_vars.is_empty() || free_real_vars.size > 0) {
    return { tag: 'undeclared-vars', variables: { sentence: [...free_sentence_vars], real: [...free_real_vars] } }
  }

  const limit_ms = options?.limit_ms ?? EVALUATE_LIMIT_MS
  const guard = options?.guard ?? unguarded
  let timed_out = false
  const timer = setTimeout(() => {
    timed_out = true
    interrupt_z3(ctx)
  }, limit_ms)
  try {
    return await evaluate_in_model(ctx, model, tt, c_or_re, state_values, guard, options?.keep_unevaluated === true, options?.api)
  } catch (error) {
    if (is_interruption(ctx, error)) {
      return not_evaluated(timed_out ? 'timeout' : 'unavailable', limit_ms)
    }
    throw error
  } finally {
    clearTimeout(timer)
  }
}

// Replace a conditional by its marginal only when the actual model
// certifies independence and the conditioning event has positive mass.
// Do this before forming denominator guards so even the guards avoid
// high-degree sums. No change is made to the input used for solving.
const simplify_conditionals = (
  tt: TruthTable, input: ConstraintOrRealExpr,
  independent: (event: number[], given: number[]) => boolean,
): ConstraintOrRealExpr => {
  const real = (e: RealExpr): RealExpr => {
    switch (e.tag) {
      case 'given_probability':
        return independent(tt.compute_dnf(e.arg), tt.compute_dnf(e.given)) ? { tag: 'probability', arg: e.arg } : e
      case 'negative': return { ...e, expr: real(e.expr) }
      case 'power': return { ...e, base: real(e.base) }
      case 'divide': return { ...e, numerator: real(e.numerator), denominator: real(e.denominator) }
      case 'plus': case 'minus': case 'multiply': return { ...e, left: real(e.left), right: real(e.right) }
      default: return e
    }
  }
  const constraint = (c: Constraint): Constraint => {
    switch (c.tag) {
      case 'negation': return { ...c, constraint: constraint(c.constraint) }
      case 'biconditional': case 'conditional': case 'conjunction': case 'disjunction':
        return { ...c, left: constraint(c.left), right: constraint(c.right) }
      default: return { ...c, left: real(c.left), right: real(c.right) }
    }
  }
  return input.tag === 'constraint' ? { ...input, constraint: constraint(input.constraint) }
    : { ...input, real_expr: real(input.real_expr) }
}

const evaluate_in_model = async <CtxKey extends string>(
  ctx: Context<CtxKey>,
  model: Model<CtxKey>,
  tt: TruthTable,
  c_or_re: ConstraintOrRealExpr,
  state_values: StateValues<CtxKey> | undefined,
  guard: Z3CallGuard,
  keep_unevaluated: boolean,
  api?: Z3LowLevel['Z3'],
): Promise<FancyEvaluatorOutput> => {
  // An interrupt left pending (see interrupt_z3) would make the synchronous
  // `model.eval` below fail with "canceled".
  await clear_pending_interrupt(ctx, guard)
  if (state_values?.independent) c_or_re = simplify_conditionals(tt, c_or_re, state_values.independent)
  const values = values_of_model(model)
  const constant = (name: string): Arith<CtxKey> => {
    let value = values.constants.get(name) as Arith<CtxKey> | undefined
    if (value === undefined) {
      // Model completion gives a value to variables Z3 left unassigned (for
      // example `x` in `0*x = 0`), which would otherwise stay symbolic.
      value = model.eval(ctx.Const(name, ctx.Real.sort()), true) as Arith<CtxKey>
      values.constants.set(name, value)
    }
    return value
  }
  const simplify = (expr: Expr<CtxKey>): Promise<Expr<CtxKey>> => exact_simplify(ctx, expr, guard)

  // The last state has no variable of its own in the solver input: its value
  // is one minus the others. Work that out once per model, not once per use.
  const n_states = tt.n_states()
  const index_last = n_states - 1  // TODO: put this in a function.
  let last_value = state_values?.get(index_last)
  const state_value = (index: number): Arith<CtxKey> => {
    if (index === index_last && last_value !== undefined) {
      return last_value
    }
    return state_values?.get(index) ?? constant(state_index_id(index))
  }
  const need_last_state = async (needed: boolean): Promise<void> => {
    if (!needed || last_value !== undefined) {
      return
    }
    last_value = values.last_state.get(n_states) as Arith<CtxKey> | undefined
    if (last_value === undefined) {
      const one = ctx.Real.val(1)
      const others = Array.from({ length: index_last }, (_, index) => state_value(index))
      last_value = others.length === 0 ? one
        : await simplify(ctx.Sub(one, others.length === 1 ? others[0] : ctx.Sum(others[0], ...others.slice(1)))) as Arith<CtxKey>
      values.last_state.set(n_states, last_value)
    }
  }
  const lookup: ValueLookup<CtxKey> = { state: state_value, marginal: state_values?.marginal, variable: (id) => constant(real_variable_id(id)) }

  // true or false when Z3 decides the constraint, undefined when it does not.
  const truth_value = async (constraint: Constraint): Promise<boolean | undefined> => {
    const translated = translate_constraint(tt, constraint)
    await need_last_state(constraint_mentions_state(translated, index_last))
    const text = (await simplify(constraint_to_bool(ctx, model, translated, undefined, lookup))).sexpr()
    return text === 'true' ? true : text === 'false' ? false : undefined
  }

  // 'yes' when some denominator anywhere in the input is zero in this model.
  const has_undefined_term = async (): Promise<'yes' | 'no' | 'undecided'> => {
    let undecided = false
    for (const c of div0_conditions_in_constraint_or_real_expr(c_or_re)) {
      const nonzero = await truth_value(c)
      if (nonzero === false) {
        return 'yes'
      }
      undecided ||= nonzero === undefined
    }
    return undecided ? 'undecided' : 'no'
  }

  if (c_or_re.tag === 'constraint') {
    // Use the same branch-local definedness transformation as the solver.
    // A global denominator precheck incorrectly makes a true disjunction such
    // as `true v undefined` evaluate as division-by-zero.
    const translated = translate_constraint(tt, c_or_re.constraint)
    const guarded = guard_div0_conditions_in_constraint(translated)
    await need_last_state(constraint_mentions_state(guarded, index_last))
    const text = (await simplify(constraint_to_bool(ctx, model, guarded, undefined, lookup))).sexpr()
    if (text !== 'true' && text !== 'false') {
      return not_evaluated('undecided')
    }
    const is_true = text === 'true'
    // The note is added only when a zero denominator is certain.
    return await has_undefined_term() === 'yes' ? { tag: 'bool-result', result: is_true, undefined_terms: true } : { tag: 'bool-result', result: is_true }
  }

  const undefined_term = await has_undefined_term()
  if (undefined_term === 'yes') {
    // found a denominator equal to zero!
    return { tag: 'div0' }
  } else if (undefined_term === 'undecided') {
    return not_evaluated('undecided')
  }

  const translated = translate_real_expr(tt, c_or_re.real_expr)
  await need_last_state(real_expr_mentions_state(translated, index_last))
  const value_expr = await simplify(real_expr_to_arith(ctx, model, translated, undefined, lookup))
  const output = read_assignment(value_expr, api)
  // Anything but a number means Z3 did not finish the arithmetic.
  return output.tag === 'unknown' && !keep_unevaluated ? not_evaluated('undecided') : { tag: 'result', result: output }
}

const int_to_s = (i: number): S => {
  if (i < 0) {
    return ['-', (-i).toString()]
  } else {
    return i.toString()
  }
}

export const poly_s = (cs: number[]) => {
  if (cs.length === 0) {
    return '0'
  } else if (cs.length === 1) {
    return int_to_s(cs[0]).toString()
  } else if (cs.length === 2) {
    return ['+', ['*', int_to_s(cs[0]), 'x'], cs[1].toString()]
  } else {
    const ret: S = ['+']
    for (const [index, c] of cs.entries()) {
      const exp = cs.length - index - 1
      if (exp === 0) {
        ret.push(int_to_s(c))
      } else if (exp === 1) {
        if (c === 1) {
          ret.push('x')
        } else if (c === 0) {
          // skip!
        } else {
          ret.push(['*', int_to_s(c), 'x'])
        }
      } else {
        if (c === 1) {
          ret.push(['^', 'x', exp.toString()])
        } else if (c === -1) {
          ret.push(['-', ['^', 'x', exp.toString()]])
        } else if (c === 0) {
          // skip!
        } else {
          ret.push(['*', int_to_s(c), ['^', 'x', exp.toString()]])
        }
      }
    }
    return ret
  }
}

export const model_assignment_output_to_string = (output: ModelAssignmentOutput): string => {
  const sub = (output: ModelAssignmentOutput): string => model_assignment_output_to_string(output)
  const wrap = (output: ModelAssignmentOutput, extra_wraps: ModelAssignmentOutput['tag'][] = []): string => {
    if (output.tag === 'literal' || output.tag === 'negative' || extra_wraps.includes(output.tag)) {
      return sub(output)
    } else {
      return `(${sub(output)})`
    }
  }

  if (output.tag === 'literal') {
    return literal_text(output)
  } else if (output.tag === 'negative') {
    return `-${wrap(output.inner)}`
  } else if (output.tag === 'rational') {
    return `${wrap(output.numerator)} / ${wrap(output.denominator)}`
  } else if (output.tag === 'root-obj') {
    return `(root-obj ${output.index} (${wrap(output.a)} * x^2 + ${wrap(output.b)} * x + ${wrap(output.c)}))`
  } else if (output.tag === 'generic-root-obj') {
    const terms_str = output.coefficients.map((c, index) => {
      const exp = output.coefficients.length - index - 1
      if (exp === 0) {
        return c
      } else if (exp === 1) {
        return `${c} * x`
      } else if (exp >= 2) {
        return `${c} * x^${exp}`
      } else {
        throw new Error('fallthrough!')
      }
    }).join(' + ')
    return `(root-obj ${output.index} (${terms_str}))`
  } else if (output.tag === 'unknown') {
    return s_to_string(output.s, false)
  } else {
    return fallthrough('model_assignment_output_to_string', output)
  }
}

// // Should be *mostly* simplified, but still might run into issues so this function is here just in case.
// const simplify_model_assignment_output = (output: ModelAssignmentOutput): ModelAssignmentOutput => {
//   throw new Error('unimplemented')
// }

const parse_int = (a: string): Res<number, string> => {
  const as_int = parseInt (a)
  if (isNaN(as_int)) {
    return [false, `Parsing '${a}' as int gave a NaN!`]
  } else {
    return [true, as_int]
  }
}

const parse_float = (a: string): Res<number, string> => {
  const as_float = parseFloat(a)
  if (isNaN(as_float)) {
    return [false, `Parsing '${a}' as float gave a NaN!`]
  } else {
    return [true, as_float]
  }
}

// const parse_s_integer = (term: S): number | undefined => {
//   const a = spv('a')
//   return match_s(term, [
//     clause({ a: 'string' }, ['-', a], (m) => {
//       return -assert_result(parse_int(m('a')))
//     }),
//     clause({ a: 'string' }, a, (m) => {
//       return assert_result(parse_int(m('a')))
//     }),
//   ])
// }

// [coefficient, degree, exact coefficient digits]
const parse_poly_term = (term: S): [number, number, string] => {
  const c = spv('c')
  const exp = spv('exp')
  const pi = (s: string): number => assert_result(parse_int(s))
  type Term = [number, number, string]
  return match_s(term, [
    clause<{ c: 'string' }, Term>({ c: 'string' }, c, (m) => {
      const [is_int, as_int] = parse_int(m('c'))
      if (is_int) {
        return [as_int, 0, m('c')]
      } else {
        // Then we just saw an 'x' and we should return 1 for both the coefficient and the degree.
        return [1, 1, '1']
      }
    }),
    clause<{ c: 'string' }, Term>({ c: 'string' }, ['-', c], (m) => {
      const [is_int, as_int] = parse_int(m('c'))
      if (is_int) {
        return [-as_int, 0, `-${m('c')}`]
      } else {
        return [-1, 1, '-1']
      }
    }),
    clause<{ exp: 'string' }, Term>({ exp: 'string' }, ['^', 'x', exp], (m) => {
      return [1, pi(m('exp')), '1']
    }),
    clause<{ exp: 'string' }, Term>({ exp: 'string' }, ['-', ['^', 'x', exp]], (m) => {
      return [-1, pi(m('exp')), '-1']
    }),
    clause<{ c: 'string' }, Term>({ c: 'string' }, ['*', c, 'x'], (m) => {
      return [pi(m('c')), 1, m('c')]
    }),
    clause<{ c: 'string' }, Term>({ c: 'string' }, ['*', ['-', c], 'x'], (m) => {
      return [-pi(m('c')), 1, `-${m('c')}`]
    }),
    clause<{ c: 'string', exp: 'string' }, Term>({ c: 'string', exp: 'string' }, ['*', c, ['^', 'x', exp]], (m) => {
      return [pi(m('c')), assert_result(parse_int(m('exp'))), m('c')]
    }),
    clause<{ c: 'string', exp: 'string' }, Term>({ c: 'string', exp: 'string' }, ['*', ['-', c], ['^', 'x', exp]], (m) => {
      return [-pi(m('c')), assert_result(parse_int(m('exp'))), `-${m('c')}`]
    }),
  ])
}

export const parse_to_assignment = (s: S): ModelAssignmentOutput => {
  // const [a, b, c, d] = [spv('a'), spv('b'), spv('c'), spv('d')]
  const [a, b] = [spv('a'), spv('b')]
  return match_s(s, [
    clause<{ a: 'string' }, ModelAssignmentOutput>({ a: 'string' }, a, (m) => {
      const ma = m('a')
      const as_float = assert_result(parse_float(ma))
      // Z3 prints an integer-valued real as e.g. `12.0`. Keep its exact digits
      // whenever a double cannot hold them.
      const integer_digits = /^([0-9]+)(?:\.0+)?$/.exec(ma)?.[1]
      if (integer_digits !== undefined) {
        return Number.isSafeInteger(as_float) ? { tag: 'literal', value: as_float } : { tag: 'literal', value: as_float, source: integer_digits.replace(/^0+(?=[0-9])/, '') }
      }
      return as_float.toString() === ma ? { tag: 'literal', value: as_float } : { tag: 'literal', value: as_float, source: ma }
    }),
    clause<{ a: 's' }, ModelAssignmentOutput>({ a: 's' }, ['-', a], (m) => {
      const inner = parse_to_assignment(m('a'))
      return { tag: 'negative', inner }
    }),
    clause<{ a: 'string', b: 'string' }, ModelAssignmentOutput>({ a: 'string', b: 'string' }, ['/', a, b], (m) => {
      const numerator = parse_to_assignment(m('a'))
      const denominator = parse_to_assignment(m('b'))
      return { tag: 'rational', numerator, denominator }
    }),
    // clause<{ a: 's', b: 's', c: 's', d: 'string' }, ModelAssignmentOutput>(
    //   { a: 's', b: 's', c: 's', d: 'string' },
    //   ['root-obj', ['+', ['*', a, ['^', 'x', '2']], ['*', b], c], d],
    //   (m) => {
    //     const af = parse_to_assignment(m('a'))
    //     const bf = parse_to_assignment(m('b'))
    //     const cf = parse_to_assignment(m('c'))
    //     const di = assert_result(parse_int(m('d')))

    //     return { tag: 'root-obj', index: di, a: af, b: bf, c: cf }
    //   }),
      default_clause<ModelAssignmentOutput>((s) => {
        const t = s('s')
        if (Array.isArray(t) && t.length > 2 && t[0] === 'root-obj') {
          // super-hacky but it's fine.
          // it's of the form
          // ['root-obj', ['+'], index]
          const sum_s = assert_exists(as_array(t[1]), 'missing sum in root-obj!')
          if (sum_s.length <= 1) {
            throw new Error('sum_s in root-obj doesn\'t have enough terms!')
          }
          assert(sum_s[0] === '+', `first element of sum isn\'t '+', but is instead '${sum_s[0]}'!`)

          const coefficients: number[] = []
          const sources: string[] = []
          const n_terms = sum_s.length - 1  // -1 to exclude leading '+'.
          let largest_exp = 0
          let previous_exp: number | undefined = undefined
          for (let term_index = 0; term_index < n_terms; term_index++) {
            const term = assert_exists(sum_s[1 + term_index], `term missing at index ${1 + term_index!}`)
            const [c, exp, source] = parse_poly_term(term)
            if (previous_exp !== undefined && previous_exp <= exp) {
              throw new Error('Expected exponents to monotonically decrease in polynomial!')
            }
            if (previous_exp !== undefined) {
              for (let exp_gap = previous_exp - 1; exp_gap > exp; exp_gap--) {
                coefficients.push(0)
                sources.push('0')
              }
            }
            coefficients.push(c)
            sources.push(source)

            largest_exp = Math.max(largest_exp, exp)
            previous_exp = exp
          }
          if (previous_exp !== undefined) {
            for (let exp_gap = previous_exp - 1; exp_gap >= 0; exp_gap--) {
              coefficients.push(0)
              sources.push('0')
            }
          }
          
          const index_s = assert_exists(t[2], 'missing index!')
          const index = typeof index_s === 'string' ? assert_result(parse_int(index_s))
            : typeof index_s === 'number' ? index_s
            : -1
          // Doubles cannot hold large coefficients exactly; keep Z3's digits.
          const needs_exact = coefficients.some((coefficient) => !Number.isSafeInteger(coefficient))
          const have_exact = sources.every((source) => /^-?[0-9]+$/.test(source))
          return needs_exact && have_exact
            ? { tag: 'generic-root-obj', degree: largest_exp, coefficients, index, coefficient_sources: sources }
            : { tag: 'generic-root-obj', degree: largest_exp, coefficients, index }
        } else {
          return { tag: 'unknown', s: s('s') }
        }
      })
  ])
}

export const model_assignment_output_to_s = (output: ModelAssignmentOutput): S => {
  const sub = (output: ModelAssignmentOutput): S => model_assignment_output_to_s(output)
  if (output.tag === 'literal') {
    return literal_text(output)
  } else if (output.tag === 'negative') {
    return ['-', sub(output.inner)]
  } else if (output.tag === 'rational') {
    return ['/', sub(output.numerator), sub(output.denominator)]
  } else if (output.tag === 'root-obj') {
    return ['root-obj', ['+', ['*', sub(output.a), ['^', 'x', '2']], ['*', sub(output.b), 'x'], sub(output.c)], output.index.toString()]
  } else if (output.tag === 'generic-root-obj') {
    const terms = output.coefficients.map((c, index) => {
      const exp = output.coefficients.length - index - 1
      if (exp === 0) {
        return c
      } else if (exp === 1) {
        return ['*', c, 'x']
      } else if (exp >= 2) {
        // return `${c} * x^${exp}`
        return ['*', c, ['^', 'x', exp]]
      } else {
        throw new Error('fallthrough!')
      }
    })
    return ['root-obj', ['+', ...terms], output.index]
  } else if (output.tag === 'unknown') {
    return output.s
  } else {
    return fallthrough('model_assignment_output_to_s', output)
  }
}

export const polynomial_text = (coefficients: bigint[]): string => {
  const degree = coefficients.length - 1
  let text = ''
  coefficients.forEach((c, index) => {
    if (c === 0n) {
      return
    }
    const exp = degree - index
    const size = c < 0n ? -c : c
    const power = exp === 1 ? 'x' : `x^${exp}`
    const term = exp === 0 ? size.toString() : size === 1n ? power : `${size}*${power}`
    text += text === '' ? (c < 0n ? `-${term}` : term) : (c < 0n ? ` - ${term}` : ` + ${term}`)
  })
  return text === '' ? '0' : text
}

/**
 * A value that Z3 left unevaluated (the `s` of an `unknown` output) in the
 * notation of the model table, for example `1 - Root #1 of (2*x^65 - 1)`.
 * Z3 leaves a value like that when working it out would give an algebraic
 * number of too high a degree. The text is exact: nothing is approximated,
 * and a part that is not recognized is given as Z3 printed it.
 */
export const unevaluated_value_text = (s: S): string => {
  // A text and how tightly it binds: 0 a sum, 1 a product or quotient,
  // 2 the same with a leading minus sign, 3 a power or a root, 4 a plain number.
  type Part = [string, number]
  const wrap = ([text, level]: Part, at_least: number): string => level >= at_least ? text : `(${text})`
  const as_printed = (t: S): Part => [s_to_string(t, false), 4]

  const number = (output: ModelAssignmentOutput): Part | undefined => {
    if (output.tag === 'literal') {
      return [literal_text(output), 4]
    } else if (output.tag === 'negative') {
      const inner = number(output.inner)
      return inner === undefined ? undefined : [`-${wrap(inner, 1)}`, 2]
    } else if (output.tag === 'rational') {
      const [numerator, denominator] = [number(output.numerator), number(output.denominator)]
      return numerator === undefined || denominator === undefined ? undefined : [`${wrap(numerator, 4)}/${wrap(denominator, 4)}`, 1]
    } else if (output.tag === 'generic-root-obj') {
      return [`Root #${output.index} of (${polynomial_text(exact_coefficients(output))})`, 3]
    }
    return undefined
  }

  const part = (t: S): Part => {
    let parsed: ModelAssignmentOutput | undefined
    try {
      parsed = parse_to_assignment(t)
    } catch {
      parsed = undefined
    }
    const as_number = parsed === undefined ? undefined : number(parsed)
    if (as_number !== undefined) {
      return as_number
    }
    if (!Array.isArray(t) || t.length < 2 || typeof t[0] !== 'string') {
      return as_printed(t)
    }
    const parts = t.slice(1).map(part)
    const op = t[0]
    const negated = (p: Part): Part => p[1] === 2 ? [p[0].slice(1), 1] : [`-${wrap(p, 1)}`, 2]
    if (op === '+' || (op === '-' && parts.length >= 2)) {
      let text = wrap(parts[0], 0)
      for (const p of parts.slice(1)) {
        // Subtracting, or adding something that starts with a minus sign.
        const minus = (op === '-') !== (p[1] === 2)
        const term: Part = p[1] === 2 ? [p[0].slice(1), 1] : p
        text += `${minus ? ' - ' : ' + '}${wrap(term, 1)}`
      }
      return [text, 0]
    } else if (op === '-') {
      return negated(parts[0])
    } else if (op === '*') {
      // A leading -1 or 1 is a sign, not a factor.
      let negative = false
      let factors = parts
      while (factors.length > 1 && (factors[0][0] === '-1' || factors[0][0] === '1')) {
        negative = negative !== (factors[0][0] === '-1')
        factors = factors.slice(1)
      }
      if (factors[0][1] === 2) {
        negative = !negative
        factors = [[factors[0][0].slice(1), 1], ...factors.slice(1)]
      }
      const product: Part = factors.length === 1 ? factors[0] : [factors.map((p, index) => wrap(p, index === 0 ? 1 : 3)).join('*'), 1]
      return negative ? negated(product) : product
    } else if (op === '/' && parts.length === 2) {
      return [`${wrap(parts[0], 1)}/${wrap(parts[1], 3)}`, 1]
    } else if (op === '^' && parts.length === 2) {
      return [`${wrap(parts[0], 4)}^${wrap(parts[1], 4)}`, 3]
    }
    return as_printed(t)
  }

  try {
    return part(s)[0]
  } catch {
    return s_to_string(s, false)
  }
}

// The values of the state variables a_1, a_2, ... in a model, as exact Z3
// numbers. `guard` lets the caller stop waiting (see WrappedSolver.solve).
export const model_to_assigned_exprs = async <CtxKey extends string>(ctx: Context<CtxKey>, model: Model<CtxKey>, guard: Z3CallGuard = unguarded): Promise<[number, Expr<CtxKey>][]> => {
  const assigned_exprs: [number, Expr<CtxKey>][] = []
  for (const decl of model.decls()) {
    if (decl.arity() !== 0) {
      // throw new Error(`model includes a function declaration with arity not equal to zero!\nname: ${decl.name()}`)
      continue
    }
    const name = decl.name().toString()
    if (!/^a_[1-9][0-9]*$/.test(name)) {
      continue
    }
    const index_str = name.substring(2)
    const parsed_index = parseInt(index_str)
    if (isNaN(parsed_index)) {
      throw new Error(`Expected model entry name to be of the form a_<number>!\nname: ${name}`)
    }
    // Variable names are 1-indexed (a_1, a_2, ...) but internal indices are 0-indexed
    const index = parsed_index - 1

    assigned_exprs.push([index, await exact_simplify(ctx, model.eval(decl.call()), guard)])
  }

  return assigned_exprs
}

// Ask Z3 about the actual algebraic numeral while its context is alive.
// The index in a root-obj identifies a particular real root. Re-solving
// the printed polynomial with floating-point coefficients can pick another.
// Keep only a presentation string and only if both rational bounds round
// identically. An ambiguous interval leaves the exact polynomial available.
const read_assignment = <C extends string>(value: Expr<C>, api?: Z3LowLevel['Z3']): ModelAssignmentOutput => {
  const result = parse_to_assignment(parse_s(value.sexpr()))
  if (result.tag !== 'generic-root-obj' || result.degree <= 2 || !api) return result
  const ctx = value.ctx.ptr
  if (!api.is_algebraic_number(ctx, value.ast)) return result
  const format = (bound: string) => {
    const [n, d = '1'] = bound.split('/')
    return rational_to_decimal_text(BigInt(n), BigInt(d))
  }
  for (const precision of [24, 48, 80]) {
    // Copy each borrowed numeral immediately, before the next Z3 call.
    const lo = api.get_numeral_string(ctx, api.get_algebraic_number_lower(ctx, value.ast, precision))
    const hi = api.get_numeral_string(ctx, api.get_algebraic_number_upper(ctx, value.ast, precision))
    const decimal = format(lo)
    if (decimal === format(hi)) {
      result.decimal = decimal
      remember_root_bounds(result, lo, hi)
      return result
    }
  }
  return result
}

export const model_to_assignments = async <CtxKey extends string>(ctx: Context<CtxKey>, model: Model<CtxKey>, guard: Z3CallGuard = unguarded, api?: Z3LowLevel['Z3']): Promise<Record<number, ModelAssignmentOutput>> => {
  const assignments_map: Record<number, ModelAssignmentOutput> = {}
  const assigned_exprs = await model_to_assigned_exprs(ctx, model, guard)
  for (const [index, expr] of assigned_exprs) {
    // `expr` is already the simplified value of the variable.
    assignments_map[index] = read_assignment(expr, api)
  }
  return assignments_map
}

// ---------- exact lifting of reduced / projective models ----------
type BigQ = { n: bigint, d: bigint }
const big_gcd = (a: bigint, b: bigint): bigint => {
  a = a < 0n ? -a : a; b = b < 0n ? -b : b
  while (b) [a, b] = [b, a % b]
  return a
}
const big_q = (n: bigint, d = 1n): BigQ => {
  if (d < 0n) { n = -n; d = -d }
  const g = big_gcd(n, d) || 1n
  return { n: n / g, d: d / g }
}
const big_mul = (a: BigQ, b: BigQ): BigQ => big_q(a.n * b.n, a.d * b.d)
const big_div = (a: BigQ, b: BigQ): BigQ => big_q(a.n * b.d, a.d * b.n)

const assignment_to_big_q = (output: ModelAssignmentOutput): BigQ | undefined => {
  if (output.tag === 'literal') {
    const text = literal_text(output)
    if (/^[0-9]+$/.test(text)) return big_q(BigInt(text), 1n)
    const dec = /^([0-9]+)\.([0-9]+)$/.exec(text)
    if (dec !== null) return big_q(BigInt(dec[1] + dec[2]), 10n ** BigInt(dec[2].length))
    return undefined
  }
  if (output.tag === 'negative') {
    const inner = assignment_to_big_q(output.inner)
    return inner === undefined ? undefined : { n: -inner.n, d: inner.d }
  }
  if (output.tag === 'rational') {
    const num = assignment_to_big_q(output.numerator)
    const den = assignment_to_big_q(output.denominator)
    if (num === undefined || den === undefined || den.n === 0n) return undefined
    return big_div(num, den)
  }
  return undefined
}

const bigint_to_literal_assignment = (b: bigint): ModelAssignmentOutput => {
  const value = Number(b)
  return Number.isSafeInteger(value) ? { tag: 'literal', value } : { tag: 'literal', value, source: b.toString() }
}

const big_q_to_assignment = (r: BigQ): ModelAssignmentOutput => {
  if (r.n < 0n) return { tag: 'negative', inner: big_q_to_assignment({ n: -r.n, d: r.d }) }
  if (r.d === 1n) return bigint_to_literal_assignment(r.n)
  return { tag: 'rational', numerator: bigint_to_literal_assignment(r.n), denominator: bigint_to_literal_assignment(r.d) }
}

const big_q_to_z3 = <CtxKey extends string>(ctx: Context<CtxKey>, r: BigQ): Arith<CtxKey> =>
  r.d === 1n ? ctx.Real.val(r.n.toString()) : ctx.Div(ctx.Real.val(r.n.toString()), ctx.Real.val(r.d.toString()))

// ---------- exact check of a model against the constraints ----------
// Thrown when a model cannot be checked with exact rational arithmetic.
class CannotCheckModel extends Error {}

const big_add = (a: BigQ, b: BigQ): BigQ => big_q(a.n * b.d + b.n * a.d, a.d * b.d)
const big_neg = (a: BigQ): BigQ => ({ n: -a.n, d: a.d })
const big_compare = (a: BigQ, b: BigQ): number => {
  const difference = a.n * b.d - b.n * a.d
  return difference < 0n ? -1 : difference > 0n ? 1 : 0
}
// The most digits (in bits) a power may have before the check is skipped.
const MAX_CHECKED_POWER_BITS = 200_000

/**
 * Whether a model satisfies the constraints, decided with exact rational
 * arithmetic and independently of Z3. `translated` are the user's constraints
 * after `translate`. The answer is undefined when it cannot be decided this
 * way: some value is irrational, a literal or exponent is unusual, or a value
 * depends on a division by zero that the guards do not settle.
 *
 * A term with a zero denominator has no value, and a comparison with such a
 * term is left open, so `true` and `false` here never depend on how Z3 reads
 * a division by zero.
 */
export const model_satisfies_constraints = (
  tt: TruthTable,
  translated: Constraint[],
  regular: boolean,
  state_assignments: Record<number, ModelAssignmentOutput>,
  variable: (id: string) => ModelAssignmentOutput | undefined,
): boolean | undefined => {
  const n_states = tt.n_states()
  const index_last = n_states - 1
  const states: BigQ[] = []
  let total = big_q(0n)
  for (let index = 0; index < n_states; index++) {
    const assigned = state_assignments[index]
    let value = assigned === undefined ? undefined : assignment_to_big_q(assigned)
    if (value === undefined) {
      if (assigned !== undefined || index !== index_last) {
        return undefined
      }
      // The solver input leaves the last state out: it is one minus the others.
      value = big_add(big_q(1n), big_neg(total))
    }
    states.push(value)
    total = big_add(total, value)
  }
  if (total.n !== total.d || states.some((value) => value.n < 0n || (regular && value.n === 0n))) {
    return false
  }
  // Over a common denominator a probability is a sum of integers.
  let denominator = 1n
  for (const value of states) {
    denominator = denominator / big_gcd(denominator, value.d) * value.d
  }
  const numerators = states.map((value) => value.n * (denominator / value.d))

  // A real value, or undefined when a denominator inside it is zero.
  const real = (expr: RealExpr): BigQ | undefined => {
    if (expr.tag === 'literal') {
      const value = assignment_to_big_q({ tag: 'literal', value: expr.value, source: expr.source ?? expr.value.toString() })
      if (value === undefined) throw new CannotCheckModel()
      return value
    } else if (expr.tag === 'variable') {
      const assigned = variable(expr.id)
      const value = assigned === undefined ? undefined : assignment_to_big_q(assigned)
      if (value === undefined) throw new CannotCheckModel()
      return value
    } else if (expr.tag === 'state_variable_sum') {
      let sum = 0n
      for (const index of expr.indices) {
        const numerator = numerators[index]
        if (numerator === undefined) throw new CannotCheckModel()
        sum += numerator
      }
      return big_q(sum, denominator)
    } else if (expr.tag === 'negative') {
      const inner = real(expr.expr)
      return inner === undefined ? undefined : big_neg(inner)
    } else if (expr.tag === 'plus' || expr.tag === 'minus' || expr.tag === 'multiply') {
      const left = real(expr.left)
      const right = real(expr.right)
      if (left === undefined || right === undefined) return undefined
      return expr.tag === 'plus' ? big_add(left, right) : expr.tag === 'minus' ? big_add(left, big_neg(right)) : big_mul(left, right)
    } else if (expr.tag === 'divide') {
      const numerator = real(expr.numerator)
      const divisor = real(expr.denominator)
      if (numerator === undefined || divisor === undefined || divisor.n === 0n) return undefined
      return big_div(numerator, divisor)
    } else if (expr.tag === 'power') {
      const exponent = checked_integer_exponent(expr.base, expr.exponent)
      const base = real(expr.base)
      if (base === undefined || (exponent < 0 && base.n === 0n)) return undefined
      const size = Math.abs(exponent)
      if ((base.n.toString(2).length + base.d.toString(2).length) * size > MAX_CHECKED_POWER_BITS) throw new CannotCheckModel()
      const power = big_q(base.n ** BigInt(size), base.d ** BigInt(size))
      return exponent < 0 ? big_div(big_q(1n), power) : power
    } else {
      // A probability that was not translated to states.
      throw new CannotCheckModel()
    }
  }

  // true, false, or undefined when a side of a comparison has no value.
  const holds = (c: Constraint): boolean | undefined => {
    if (c.tag === 'negation') {
      const inner = holds(c.constraint)
      return inner === undefined ? undefined : !inner
    } else if (c.tag === 'conjunction') {
      const left = holds(c.left)
      const right = holds(c.right)
      return left === false || right === false ? false : left === undefined || right === undefined ? undefined : true
    } else if (c.tag === 'disjunction') {
      const left = holds(c.left)
      const right = holds(c.right)
      return left === true || right === true ? true : left === undefined || right === undefined ? undefined : false
    } else if (c.tag === 'conditional') {
      const left = holds(c.left)
      const right = holds(c.right)
      return left === false || right === true ? true : left === undefined || right === undefined ? undefined : false
    } else if (c.tag === 'biconditional') {
      const left = holds(c.left)
      const right = holds(c.right)
      return left === undefined || right === undefined ? undefined : left === right
    } else {
      const left = real(c.left)
      const right = real(c.right)
      if (left === undefined || right === undefined) return undefined
      const order = big_compare(left, right)
      return c.tag === 'equal' ? order === 0
        : c.tag === 'not_equal' ? order !== 0
        : c.tag === 'less_than' ? order < 0
        : c.tag === 'less_than_or_equal' ? order <= 0
        : c.tag === 'greater_than' ? order > 0
        : order >= 0
    }
  }

  try {
    let undecided = false
    for (const constraint of translated) {
      // The guarded form is what the classic solver input asserts.
      const value = holds(guard_div0_conditions_in_constraint(constraint))
      if (value === false) {
        return false
      }
      undecided ||= value === undefined
    }
    return undecided ? undefined : true
  } catch (error) {
    if (!(error instanceof CannotCheckModel)) {
      console.error('Unable to check the model exactly', error)
    }
    return undefined
  }
}

// A clique's normalized bucket masses are exact marginals of the lifted
// model, even with repeated assignments outside the clique. A requested
// event is a union of buckets precisely when it contains every full-table
// row of each bucket it meets. Otherwise try the product decomposition.
type StateValues<C extends string> = ReadonlyMap<number, Arith<C>> & {
  independent?: (event: number[], given: number[]) => boolean
  marginal?: (indices: readonly number[]) => Arith<C> | undefined
}

const clique_queries = <C extends string>(
  ctx: Context<C>,
  lift: Extract<ModelLift, { kind: 'reduced' }>,
  probabilities: Arith<C>[][],
  cells: Record<number, ModelAssignmentOutput>,
): Pick<StateValues<C>, 'marginal' | 'independent'> => {
  const { cliques } = lift
  const disjoint = cliques.length > 1 && lift.separators.every(sep => sep.sep_buckets.length === 1)
  const sizes = cliques.map(({state_to_bucket, bucket_sizes}) => {
    const counts = bucket_sizes.map(() => 0)
    for (const bucket of state_to_bucket) counts[bucket]++
    return counts
  })
  // The lift is a product across disjoint cliques, even if the original
  // constraints did not require independence. A shared separator rules out
  // this argument. Project away every irrelevant coordinate of the event.
  const project = (indices: readonly number[]) => {
    if (!disjoint || indices.length === 0) return undefined
    const selected = new Map<string, { tuple: number[], count: number }>()
    for (const state of indices) {
      const tuple = cliques.map(c => c.state_to_bucket[state])
      const key = tuple.join(',')
      const entry = selected.get(key)
      if (entry) entry.count++
      else selected.set(key, { tuple, count: 1 })
    }
    // A proper subset of a merged cell still needs the original rows.
    for (const { tuple, count } of selected.values()) {
      if (count !== tuple.reduce((n, b, i) => n * cliques[i].bucket_sizes[b], 1)) return undefined
    }
    let tuples = [...selected.values()].map(t => t.tuple)
    const keep = new Set(cliques.keys())
    for (const i of cliques.keys()) {
      const projection = new Map<string, number[]>()
      for (const tuple of tuples) {
        const key = tuple.filter((_, j) => j !== i && keep.has(j)).join(',')
        projection.set(key, tuple)
      }
      // The projection has full fibers iff every remaining assignment
      // occurs with all buckets of clique i. Their probabilities sum to 1.
      if (projection.size * probabilities[i].length === tuples.length) {
        keep.delete(i)
        tuples = [...projection.values()]
      }
    }
    return { keep, tuples }
  }

  const independent = (event: number[], given: number[]): boolean => {
    if (!disjoint || !given.some(i => definitely_positive(cells[i]))) return false
    const x = project(event), y = project(given)
    return !!x && !!y && [...x.keep].every(i => !y.keep.has(i))
  }

  const marginal = (indices: readonly number[]) => {
    if (new Set(indices).size !== indices.length) return undefined
    for (const [i, clique] of cliques.entries()) {
      const hits = new Map<number, number>()
      for (const state of indices) {
        const bucket = clique.state_to_bucket[state]
        hits.set(bucket, (hits.get(bucket) ?? 0) + 1)
      }
      if (![...hits].every(([b, n]) => n === sizes[i][b])) continue
      const terms = [...hits.keys()].map(b => probabilities[i][b])
      if (terms.length === sizes[i].length) return ctx.Real.val(1)
      if (terms.length === 1) return terms[0]
      // Use this shortcut only when it actually shrinks the sum.
      if (terms.length < indices.length) return ctx.Sum(terms[0], ...terms.slice(1))
    }
    if (indices.length < 2) return undefined
    const projected = project(indices)
    if (!projected) return undefined
    const { tuples, keep } = projected
    if (tuples.length >= indices.length) return undefined
    const product = (terms: Arith<C>[]) => terms.length === 0 ? ctx.Real.val(1)
      : terms.length === 1 ? terms[0] : ctx.Product(terms[0], ...terms.slice(1))
    const common: Arith<C>[] = []
    for (const i of keep) {
      if (tuples.every(t => t[i] === tuples[0][i])) {
        common.push(probabilities[i][tuples[0][i]])
        keep.delete(i)
      }
    }
    if (keep.size === 0) return product(common)
    const terms = tuples.map(tuple => product([...keep].map(i => probabilities[i][tuple[i]])))
    return product([...common, ctx.Sum(terms[0], ...terms.slice(1))])
  }
  return { marginal, independent }
}

const lift_reduced_model = async <CtxKey extends string>(
  ctx: Context<CtxKey>,
  model: Model<CtxKey>,
  lift: Extract<ModelLift, { kind: 'reduced' }>,
  guard: Z3CallGuard,
  api: Z3LowLevel['Z3'],
): Promise<{ state_assignments: Record<number, ModelAssignmentOutput>, state_values: StateValues<CtxKey> }> => {
  // Every piece of exact arithmetic runs in Z3's worker thread, where the time
  // limit can interrupt it. Only single values are read on this thread.
  const simplify = async (expr: Expr<CtxKey>): Promise<Arith<CtxKey>> => await exact_simplify(ctx, expr, guard) as Arith<CtxKey>
  const model_value = (name: string): Arith<CtxKey> => model.eval(ctx.Const(name, ctx.Real.sort()), true) as Arith<CtxKey>

  // 1. Evaluate every clique bucket value in the reduced model.
  const raw_bucket_vals: Arith<CtxKey>[][] = []
  for (const clique of lift.cliques) {
    const vals: Arith<CtxKey>[] = []
    for (const be of clique.bucket_exprs) {
      if (be.kind === 'zero') {
        vals.push(ctx.Real.val(0))
      } else if (be.kind === 'one') {
        vals.push(ctx.Real.val(1))
      } else if (be.kind === 'var') {
        vals.push(await simplify(model_value(be.name)))
      } else {
        const other_exprs = be.others.map(model_value)
        const sum_expr = other_exprs.length === 1 ? other_exprs[0] : ctx.Sum(other_exprs[0], ...other_exprs.slice(1))
        vals.push(await simplify(ctx.Sub(ctx.Real.val(1), sum_expr)))
      }
    }
    raw_bucket_vals.push(vals)
  }

  // 2. Normalize if projective (single clique with one positive bucket fixed to 1).
  let bucket_probs: Arith<CtxKey>[][]
  if (lift.projective && raw_bucket_vals.length === 1) {
    const vals = raw_bucket_vals[0]
    const total = vals.length === 1 ? vals[0] : await simplify(ctx.Sum(vals[0], ...vals.slice(1)))
    const norm: Arith<CtxKey>[] = []
    for (const v of vals) {
      norm.push(await simplify(ctx.Div(v, total)))
    }
    bucket_probs = [norm]
  } else {
    bucket_probs = raw_bucket_vals
  }

  // 3. Evaluate separator marginals (computed in clique_a).
  const sep_probs: Arith<CtxKey>[][] = []
  for (const sep of lift.separators) {
    const clique_vals = bucket_probs[sep.clique_a]
    const svals: Arith<CtxKey>[] = []
    for (const bs of sep.sep_buckets) {
      if (bs.length === 0) {
        svals.push(ctx.Real.val(0))
      } else if (bs.length === 1) {
        svals.push(clique_vals[bs[0]])
      } else {
        svals.push(await simplify(ctx.Sum(clique_vals[bs[0]], ...bs.slice(1).map(bi => clique_vals[bi]))))
      }
    }
    sep_probs.push(svals)
  }

  const n_orig = lift.cliques[0].state_to_bucket.length
  const state_assignments: Record<number, ModelAssignmentOutput> = {}
  const state_values = new Map<number, Arith<CtxKey>>()

  // 4. Fast exact BigInt rational path when every bucket and separator value is rational.
  const bucket_qs = bucket_probs.map(row => row.map(v => assignment_to_big_q(parse_to_assignment(parse_s(v.sexpr())))))
  const sep_qs = sep_probs.map(row => row.map(v => assignment_to_big_q(parse_to_assignment(parse_s(v.sexpr())))))
  const all_rational = bucket_qs.every(row => row.every(x => x !== undefined)) && sep_qs.every(row => row.every(x => x !== undefined))

  if (all_rational) {
    const cache = new Map<string, { assign: ModelAssignmentOutput, arith: Arith<CtxKey> }>()
    for (let i = 0; i < n_orig; i++) {
      const key = lift.cliques.map(c => c.state_to_bucket[i]).join(',') + '|' + lift.separators.map(s => s.state_to_sep_id[i]).join(',')
      let entry = cache.get(key)
      if (entry === undefined) {
        let num = big_q(1n, 1n)
        let is_zero = false
        for (let ci = 0; ci < lift.cliques.length; ci++) {
          const bi = lift.cliques[ci].state_to_bucket[i]
          const bq = bucket_qs[ci][bi]!
          if (bq.n === 0n) { is_zero = true; break }
          const sz = BigInt(lift.cliques[ci].bucket_sizes[bi])
          num = big_mul(num, big_q(bq.n, bq.d * sz))
        }
        if (!is_zero) {
          for (let ei = 0; ei < lift.separators.length; ei++) {
            const sid = lift.separators[ei].state_to_sep_id[i]
            const sq = sep_qs[ei][sid]!
            if (sq.n === 0n) { is_zero = true; break }
            num = big_div(num, sq)
          }
        }
        const final_q = is_zero ? big_q(0n, 1n) : num
        entry = { assign: big_q_to_assignment(final_q), arith: big_q_to_z3(ctx, final_q) }
        cache.set(key, entry)
      }
      state_assignments[i] = entry.assign
      state_values.set(i, entry.arith)
    }
    return { state_assignments, state_values }
  }

  // Avoid adding dozens of high-degree algebraic state values to recover
  // a marginal we already have. Rational sums need no extra index.
  const queries = clique_queries(ctx, lift, bucket_probs, state_assignments)

  // 5. General exact algebraic path (handles root-obj irrationals cleanly, cached per bucket tuple).
  const is_zero_arith = (a: Arith<CtxKey>): boolean => {
    const sx = a.sexpr()
    return sx === '0' || sx === '0.0'
  }
  const cache = new Map<string, { assign: ModelAssignmentOutput, arith: Arith<CtxKey> }>()
  for (let i = 0; i < n_orig; i++) {
    const key = lift.cliques.map(c => c.state_to_bucket[i]).join(',') + '|' + lift.separators.map(s => s.state_to_sep_id[i]).join(',')
    let entry = cache.get(key)
    if (entry === undefined) {
      let is_zero = false
      const num_factors: Arith<CtxKey>[] = []
      for (let ci = 0; ci < lift.cliques.length; ci++) {
        const bi = lift.cliques[ci].state_to_bucket[i]
        const bv = bucket_probs[ci][bi]
        if (is_zero_arith(bv)) { is_zero = true; break }
        const sz = lift.cliques[ci].bucket_sizes[bi]
        num_factors.push(sz === 1 ? bv : ctx.Div(bv, ctx.Real.val(sz)))
      }
      const den_factors: Arith<CtxKey>[] = []
      if (!is_zero) {
        for (let ei = 0; ei < lift.separators.length; ei++) {
          const sid = lift.separators[ei].state_to_sep_id[i]
          const sv = sep_probs[ei][sid]
          if (is_zero_arith(sv)) { is_zero = true; break }
          den_factors.push(sv)
        }
      }
      let arith: Arith<CtxKey>
      if (is_zero) {
        arith = ctx.Real.val(0)
      } else {
        const num_expr = num_factors.length === 1 ? num_factors[0] : ctx.Product(num_factors[0], ...num_factors.slice(1))
        const raw = den_factors.length === 0
          ? num_expr
          : ctx.Div(num_expr, den_factors.length === 1 ? den_factors[0] : ctx.Product(den_factors[0], ...den_factors.slice(1)))
        arith = await simplify(raw)
      }
      entry = { assign: read_assignment(arith, api), arith }
      cache.set(key, entry)
    }
    state_assignments[i] = entry.assign
    state_values.set(i, entry.arith)
  }
  return { state_assignments, state_values: Object.assign(state_values, queries) }
}

// Where the evaluator gets the value of a state or of a real variable. Without
// one, the expression is built over Z3 constants, as the solver input is.
type ValueLookup<CtxKey extends string> = {
  marginal?: StateValues<CtxKey>['marginal']
  state(index: number): Arith<CtxKey>
  variable(id: string): Arith<CtxKey>
}

export const real_expr_to_arith = <CtxKey extends string>(
  ctx: Context<CtxKey>,
  model: Model<CtxKey>,
  expr: RealExpr,
  state_values?: StateValues<CtxKey>,
  lookup?: ValueLookup<CtxKey>,
): Arith<CtxKey> => {
  const sub = (expr: RealExpr): Arith<CtxKey> => real_expr_to_arith(ctx, model, expr, state_values, lookup)
  if (expr.tag === 'divide') {
    return ctx.Div(sub(expr.numerator), sub(expr.denominator))
  } else if (expr.tag === 'given_probability') {
    throw new Error('Unable to convert conditional probability to a Z3 arith expression!')
  } else if (expr.tag === 'literal') {
    return ctx.Real.val(expr.source ?? expr.value)
  } else if (expr.tag === 'minus') {
    return ctx.Sub(sub(expr.left), sub(expr.right))
  } else if (expr.tag === 'multiply') {
    return ctx.Product(sub(expr.left), sub(expr.right))
  } else if (expr.tag === 'negative') {
    return ctx.Neg(sub(expr.expr))
  } else if (expr.tag === 'plus') {
    return ctx.Sum(sub(expr.left), sub(expr.right))
  } else if (expr.tag === 'power') {
    const exp = checked_integer_exponent(expr.base, expr.exponent)
    const base = sub(expr.base)
    const product = (count: number): Arith<CtxKey> => {
      if (count === 0) {
        return ctx.Real.val(1)
      }
      return ctx.Product(base, ...Array.from({ length: count - 1 }, () => base))
    }
    return exp < 0 ? ctx.Div(ctx.Real.val(1), product(-exp)) : product(exp)
  } else if (expr.tag === 'probability') {
    throw new Error('Unable to convert probability to a Z3 arith expression!')
  } else if (expr.tag === 'state_variable_sum') {
    if (expr.indices.length === 0) {
      return ctx.Real.val(0)
    } else {
      const marginal = lookup?.marginal?.(expr.indices)
      if (marginal !== undefined) return marginal
      const state_arith = (state_index: number): Arith<CtxKey> =>
        lookup?.state(state_index) ?? state_values?.get(state_index) ?? ctx.Const(state_index_id(state_index), ctx.Real.sort())
      const first_var_expr = state_arith(expr.indices[0])
      const rest_var_exprs = expr.indices.slice(1).map(state_arith)
      return ctx.Sum(first_var_expr, ...rest_var_exprs)
    }
  } else if (expr.tag === 'variable') {
    return lookup?.variable(expr.id) ?? ctx.Const(real_variable_id(expr.id), ctx.Real.sort())
  } else {
    return fallthrough('real_expr_to_arith', expr)
  }
}

export const constraint_to_bool = <CtxKey extends string>(
  ctx: Context<CtxKey>,
  model: Model<CtxKey>,
  c: Constraint,
  state_values?: StateValues<CtxKey>,
  lookup?: ValueLookup<CtxKey>,
): Bool<CtxKey> => {
  const sub = (c: Constraint): Bool<CtxKey> => constraint_to_bool(ctx, model, c, state_values, lookup)
  const sub_real = (e: RealExpr): Arith<CtxKey> => real_expr_to_arith(ctx, model, e, state_values, lookup)
  if (c.tag === 'biconditional') {
    return ctx.Iff(sub(c.left), sub(c.right))
  } else if (c.tag === 'conditional') {
    return ctx.Implies(sub(c.left), sub(c.right))
  } else if (c.tag === 'conjunction') {
    return ctx.And(sub(c.left), sub(c.right))
  } else if (c.tag === 'disjunction') {
    return ctx.Or(sub(c.left), sub(c.right))
  } else if (c.tag === 'equal') {
    return ctx.Eq(sub_real(c.left), sub_real(c.right))
  } else if (c.tag === 'greater_than') {
    return ctx.GT(sub_real(c.left), sub_real(c.right))
  } else if (c.tag === 'greater_than_or_equal') {
    return ctx.GE(sub_real(c.left), sub_real(c.right))
  } else if (c.tag === 'less_than') {
    return ctx.LT(sub_real(c.left), sub_real(c.right))
  } else if (c.tag === 'less_than_or_equal') {
    return ctx.LE(sub_real(c.left), sub_real(c.right))
  } else if (c.tag === 'negation') {
    return ctx.Not(sub(c.constraint))
  } else if (c.tag === 'not_equal') {
    return ctx.Not(ctx.Eq(sub_real(c.left), sub_real(c.right)))
  } else {
    return fallthrough('constraint_to_bool', c)
  }
}

export type SolverOptions = {
  regular: boolean
  timeout_ms: number
}

export type SolverReturn<CtxKey extends string> =
  | {
    status: 'sat'
    all_constraints: Constraint[]
    tt: TruthTable
    z3_model: Model<CtxKey>
    model: Record<number, ModelAssignmentOutput>
    // solver: Solver<CtxKey>
  }
  | { status: 'unsat' | 'unknown', all_constraints: Constraint[], tt: TruthTable, model: undefined }

const DEFAULT_SOLVER_OPTIONS: SolverOptions = {
  regular: false,
  timeout_ms: 30_000,
}

// const fill_solver_options = (defaults: SolverOptions, partial: Partial<SolverOptions> | undefined): SolverOptions =>
//   ({ ...defaults, ...partial })

export const pr_sat_with_options = async <CtxKey extends string>(
  ctx: Context<CtxKey>,
  tt: TruthTable,
  constraints: Constraint[],
  options?: Partial<SolverOptions>,
): Promise<SolverReturn<CtxKey>> => {
  const { regular, timeout_ms } = { ...DEFAULT_SOLVER_OPTIONS, ...options }
  const { Solver } = ctx
  const solver = new Solver('QF_NRA');
  solver.set("timeout", timeout_ms)

  const translated = translate(tt, constraints)
  const index_to_eliminate = tt.n_states() - 1  // Only this works right now!
  // const index_to_eliminate = 0
  const enriched_constraints = enrich_constraints(tt, index_to_eliminate, regular, translated)
  const [redef, elim_constraints] = eliminate_state_variable_index(tt.n_states(), index_to_eliminate, enriched_constraints)

  const smtlib_lines = [
    ...constraints_to_smtlib_lines(tt, index_to_eliminate, elim_constraints),
    ['define-fun', `s_${index_to_eliminate}`, [], 'Real', real_expr_to_smtlib(redef)],
  ]
  const smtlib_string = smtlib_lines.map((l) => s_to_string(l, false)).join('\n')
  solver.fromString(smtlib_string)
  const result = await solver.check()

  if (result === 'sat') {
    const model = solver.model()

    const elim_var_value = await fancy_evaluate_constraint_or_real_expr(ctx, model, tt, { tag: 'real_expr', real_expr: redef }, undefined, { limit_ms: timeout_ms, keep_unevaluated: true })
    if (elim_var_value.tag !== 'result') {
      throw new Error('Oh no error when trying to calculate eliminated variable!')
    }

    const assignments = {
      ...await model_to_assignments(ctx, model),
      [index_to_eliminate]: elim_var_value.result,
    }
    return { status: 'sat', all_constraints: translated, tt, z3_model: model, model: assignments }
  } else {
    return { status: result, all_constraints: translated, tt, model: undefined }
  }
}

export const pr_sat_with_truth_table = async <CtxKey extends string>(
  ctx: Context<CtxKey>,
  tt: TruthTable,
  constraints: Constraint[],
  regular: boolean = false,
): Promise<SolverReturn<CtxKey>> => {
  return await pr_sat_with_options(ctx, tt, constraints, { regular })
}

export const pr_sat = async <CtxKey extends string>(
  ctx: Context<CtxKey>,
  constraints: Constraint[],
  regular: boolean = false,
): Promise<SolverReturn<CtxKey>> => {
  const tt = new TruthTable(variables_in_constraints(constraints))
  return pr_sat_with_truth_table(ctx, tt, constraints, regular)
}

// const ac = new AbortController()
// const as = ac.signal
// as.onabort = () => {
// }

export type WrappedSolverResult =
  | {
    status: 'sat'
    state_assignments: Record<number, ModelAssignmentOutput>
    // Values of the user's real variables, keyed by variable name.
    variable_assignments: Record<string, ModelAssignmentOutput>
    // Never blocks the page: the answer is `not-evaluated` when the exact
    // value is not found within `limit_ms` (default EVALUATE_LIMIT_MS).
    evaluate(tt: TruthTable, c_or_re: ConstraintOrRealExpr, options?: { limit_ms?: number, keep_unevaluated?: boolean }): Promise<FancyEvaluatorOutput>
  }
  | { status: 'unsat' }
  // `reason` is Z3's own explanation, or 'timeout' when the time limit ran
  // out. `found_sat` is set when Z3 answered SAT but the exact values of the
  // model could not be worked out within the time limit.
  | { status: 'unknown', reason?: string, found_sat?: true }
  // When Z3 itself failed, `message` starts with SOLVER_FAILED_PREFIX.
  | { status: 'exception', message: string }
  | { status: 'cancelled' }

/**
 * The largest part of the time limit that the short attempts may use together.
 * The deep sum-sign attempts (`remaining_share`) come on top of it: each may
 * use its own share of the time that is left when it starts.
 */
export const PORTFOLIO_SHARE = 0.25
// How long past its own limit a short attempt may run before it is interrupted.
const BACKSTOP_MS = 200
// The shortest time a scaled short attempt is given.
const MIN_ATTEMPT_MS = 20
// After SAT on an attempt that is not the last, the part of the remaining time
// that working out the model's exact values may use before the next attempt.
const MODEL_SHARE = 0.5

/** How the message of an 'exception' result starts when Z3 itself failed. */
export const SOLVER_FAILED_PREFIX = 'The solver stopped unexpectedly'
/**
 * The largest solver input given to Z3, in bytes. The text is copied onto
 * Z3's 20 MB WebAssembly stack, and overrunning that corrupts the instance.
 */
export const MAX_SOLVER_INPUT_BYTES = 16 * 1024 * 1024
// When the time limit runs out: how long before Z3 is interrupted (its own
// timeout normally answers first), how long an interrupted call may take
// before the solve answers without it, and how long after the interrupt a
// call that has still not returned is given up and Z3 is replaced.
const LIMIT_GRACE_MS = 100
const LIMIT_SETTLE_MS = 300
const ABANDON_AFTER_INTERRUPT_MS = 1000

const solver_input_bytes = (input: string): number =>
  // Solver inputs are ASCII; only count exactly when it could matter.
  input.length * 3 <= MAX_SOLVER_INPUT_BYTES ? input.length : new TextEncoder().encode(input).length

// Errors after which a Z3 instance cannot be used again, in plain words.
const z3_failure_reason = (error: unknown): string | undefined => {
  const text = String((error as { message?: unknown } | null | undefined)?.message ?? error)
  if (/maximum call stack|stack overflow/i.test(text)) {
    return 'Z3 ran out of stack space'
  } else if (/cannot enlarge memory|out of memory|\boom\b|allocation failed/i.test(text)) {
    return 'Z3 ran out of memory'
  } else if (/abort|memory access out of bounds|unreachable|table index is out of bounds|null function|RuntimeError/i.test(text)) {
    return `Z3 reported "${text.length > 120 ? `${text.slice(0, 120)}...` : text}"`
  }
  return undefined
}

const solver_failed_message = (reason: string): string => `${SOLVER_FAILED_PREFIX}: ${reason}.`

// Why a running solve stops waiting for Z3.
type StopReason =
  | { kind: 'timeout' }
  | { kind: 'failed', message: string }
  | { kind: 'replaced' }  // a cancel has already loaded a fresh Z3 instance

class SolveStopped extends Error {
  constructor(readonly reason: StopReason) {
    super(`The solve stopped (${reason.kind})`)
  }
}

/** Decides exactly whether a model satisfies the user's constraints; undefined when it cannot tell. */
export type ModelCheck = (
  state_assignments: Record<number, ModelAssignmentOutput>,
  variable: (id: string) => ModelAssignmentOutput | undefined,
) => boolean | undefined

export type SolveOptions = {
  /** When the time limit started (performance.now()); default: when solve is called. */
  started?: number
  /** Applied to a SAT answer from every input except the classic one; a model that fails it is discarded. */
  check_model?: ModelCheck
  /** The classic input, when `smtlib_string` is not it. Used if the model from `smtlib_string` fails the check. */
  classic_input?: string
}

/** One short try with an alternative input, before the fallback input. */
export type SolverAttempt = {
  smtlib: string
  strategy: SolverStrategy
  ms: number
  accept?: AttemptAccept
  lift?: ModelLift
  full_budget?: boolean
  remaining_share?: number
  /** Sound unsat-only case split: returns UNSAT iff every branch returns UNSAT. */
  unsat_branches?: string[]
}

type SolverOptions2 = {
  regular: boolean
  timeout_ms: number
  abort_signal?: AbortSignal
  cancel_fallback?: () => Promise<undefined>
  onTranslated?: (translated: Constraint[]) => void
}

const DEFAULT_SOLVER_OPTIONS2: SolverOptions2 = {
  regular: false,
  timeout_ms: 30_000,
  abort_signal: undefined,
}

export type PrSATResult = {
  constraints: {
    original: Constraint[]
    translated: Constraint[]
    extra: Constraint[]
    eliminated: Constraint[]
  }
  smtlib_input: string,
  solver_output: WrappedSolverResult
}

/** The short attempts made before the fallback input; see build_solver_plan in solver_inputs.ts. */
export const portfolio_attempts = (tt: TruthTable, constraints: Constraint[], regular: boolean, states_input: string): SolverAttempt[] =>
  build_solver_plan(tt, constraints, regular, states_input).attempts

export const pr_sat_wrapped = async (
  solver: WrappedSolver,
  tt: TruthTable,
  constraints: Constraint[],
  options?: Partial<SolverOptions2>,
): Promise<PrSATResult> => {
  const { regular, timeout_ms, abort_signal, cancel_fallback, onTranslated } = { ...DEFAULT_SOLVER_OPTIONS2, ...(options ?? {}) }
  // The time limit covers everything from here on: building the solver
  // inputs, solving, and working out the exact values of the model.
  const started = performance.now()

  const translated = translate(tt, constraints)
  onTranslated?.(translated)
  const index_to_eliminate = tt.n_states() - 1  // Only this works right now!
  const enriched_constraints = enrich_constraints(tt, index_to_eliminate, regular, translated)
  const [, elim_constraints] = eliminate_state_variable_index(tt.n_states(), index_to_eliminate, enriched_constraints)

  const smtlib_lines = constraints_to_smtlib_lines(tt, index_to_eliminate, elim_constraints)
  const smtlib_string = smtlib_lines.map((s) => s_to_string(s, false)).join('\n')
  const output_constraints = {
    original: constraints,
    translated,
    extra: enriched_constraints,
    eliminated: elim_constraints,
  }
  const without_model = (solver_output: WrappedSolverResult): PrSATResult => ({
    constraints: output_constraints,
    smtlib_input: smtlib_string + `\n(check-sat)`,
    solver_output,
  })

  const plan = build_solver_plan(tt, constraints, regular, smtlib_string)
  if (plan.instant_unsat) {
    return without_model({ status: 'unsat' })
  }

  const result = await solver.solve(plan.fallback_smtlib, timeout_ms, abort_signal, cancel_fallback, plan.attempts, plan.fallback_lift, {
    started,
    // A safety net under the reductions: a model from any input but the
    // classic one is checked against the constraints before it is accepted.
    check_model: (state_assignments, variable) => model_satisfies_constraints(tt, translated, regular, state_assignments, variable),
    classic_input: plan.fallback_smtlib === smtlib_string ? undefined : smtlib_string,
  })

  if (result.status === 'sat') {
    // Reading the remaining values counts against the same time limit.
    const read = async (real_expr: RealExpr): Promise<ModelAssignmentOutput | WrappedSolverResult> => {
      const limit_ms = Math.max(1, Math.round(timeout_ms - (performance.now() - started)))
      const value = await result.evaluate(tt, { tag: 'real_expr', real_expr }, { limit_ms, keep_unevaluated: true })
      if (abort_signal?.aborted) {
        return { status: 'cancelled' }
      } else if (value.tag === 'not-evaluated') {
        return value.reason === 'unavailable'
          ? { status: 'exception', message: solver_failed_message('the model was lost when Z3 was restarted') }
          : { status: 'unknown', reason: 'timeout', found_sat: true }
      } else if (value.tag !== 'result') {
        throw new Error('Unable to read a value from the model.')
      }
      return value.result
    }

    let state_assignments = result.state_assignments
    if (state_assignments[index_to_eliminate] === undefined) {
      // One minus the other states; see evaluate_in_model.
      const value = await read({ tag: 'state_variable_sum', indices: [index_to_eliminate] })
      if ('status' in value) {
        return without_model(value)
      }
      state_assignments = { ...state_assignments, [index_to_eliminate]: value }
    }

    const variable_assignments: Record<string, ModelAssignmentOutput> = {}
    for (const id of tt.variables.real) {
      const value = await read({ tag: 'variable', id })
      if ('status' in value) {
        return without_model(value)
      }
      variable_assignments[id] = value
    }

    return {
      constraints: output_constraints,
      smtlib_input: smtlib_string + `\n(check-sat)\n(get-model)`,
      solver_output: {
        ...result,
        state_assignments,
        variable_assignments,
        async evaluate(table, input, opts) {
          const exact = await result.evaluate(table, input, opts)
          if (exact.tag !== 'not-evaluated' || exact.reason === 'unavailable' || opts?.keep_unevaluated || table !== tt) return exact
          if (!free_sentence_variables_in_constraint_or_real_expr(input, new LetterSet(), new LetterSet([...tt.letters()])).is_empty()) return exact
          if ([...free_real_variables_in_constraint_or_real_expr(input, new Set())].some(id => !tt.variables.real.includes(id))) return exact
          return bounded_evaluation(table, input, state_assignments, variable_assignments) ?? exact
        },
      }
    }
  } else {
    return without_model(result)
  }
}

// I should probably be running z3 inside of a worker.
// Then I could just kill it if it's taking too long to cancel normally.
// Whatever I'll just be weird and do this instead.

export const run_solve_cancel_logic = async <R>(
  on_run: (signal?: AbortSignal) => Promise<R>,
  on_cancel: () => Promise<R>,
  on_slow_cancel: () => Promise<R>,
  cancel_timeout_ms: number,  // amount of time into running on_cancel that we go ahead and call on_slow_cancel.
  abort_signal?: AbortSignal,
): Promise<R> => {
  // This function is about to get more complicated -- yay!
  // On cancel, attempt interrupt.
  // If the interrupt succeeds within a certain timeout, resolve with a 'cancel' status.
  // If the interrupt does NOT succeed within the timeout, resolve anyway with a 'cancel' status.
  // Otherwise everything else should resolve normally.

  // The ways the Promise can resolve:
  // - on_run finishes.
  // - abort_signal.abort event and on_cancel finishes before given cancel timeout.
  // - abort_signal.abort event and on_cancel finishes after given cancel timeout (on_slow_cancel).

  const user_cancel = new Promise<{ tag: 'cancelled' }>((resolve) => {
    abort_signal?.addEventListener('abort', () => {
      resolve({ tag: 'cancelled' })
    }, { once: true })
  })

  const run = on_run(abort_signal).then((r) => ({ tag: 'finished' as const, result: r }))
  const result = await Promise.race([
    run,
    user_cancel,
  ])

  if (result.tag === 'finished') {
    return result.result
  } else if (result.tag === 'cancelled') {
    const cancel_result = on_cancel()
    const result = await Promise.race([
      // A fast cancel requires both the interrupted run and cancellation
      // cleanup to finish. The timeout starts when cancellation starts, not
      // after cleanup has already completed.
      Promise.all([run, cancel_result]).then(([, r]) => ({ tag: 'finished' as const, result: r })),
      sleep(cancel_timeout_ms).then(() => ({ tag: 'cancelled' as const })),
    ])

    if (result.tag === 'finished') {
      return result.result
    } else if (result.tag === 'cancelled') {
      return await on_slow_cancel()
    } else {
      return fallthrough('run_solve_cancel_logic', result)
    }
  } else {
    return fallthrough('run_solve_cancel_logic', result)
  }
}

type Z3Interface = Z3HighLevel & Z3LowLevel

// The parts of Z3's Emscripten module that this file reaches into.
type Z3Worker = { onerror?: ((event: unknown) => unknown) | null }
type Z3Threads = {
  terminateAllThreads?: () => void
  runningWorkers?: Z3Worker[]
  unusedWorkers?: Z3Worker[]
  loadWasmModuleToWorker?: (worker: Z3Worker) => unknown
}
type Z3Module = { PThread?: Z3Threads, async_cancel?: (reason?: unknown) => void }
const z3_module = (z3_interface: Z3Interface | undefined): Z3Module | undefined =>
  (z3_interface as { em?: Z3Module } | undefined)?.em

// Stops the worker threads of a Z3 instance that is being replaced. Without
// this the old instance keeps its 2 GB heap and threads (possibly still
// running an abandoned solve) for as long as the page stays open.
const terminate_z3_threads = (z3_interface: Z3Interface | undefined): void => {
  try {
    z3_module(z3_interface)?.PThread?.terminateAllThreads?.()
  } catch (error) {
    console.error('Unable to stop the previous Z3 instance', error)
  }
}

// Shuts off the low-level API of a Z3 instance that has failed. After an abort
// a call into it may never return (Z3.solver_dec_ref blocked the calling
// thread for good after an out-of-memory abort in Z3.solver_from_string), and
// z3-solver calls into it from its garbage-collection finalizers. Those
// ignore a thrown error.
const disable_z3_instance = (z3_interface: Z3Interface | undefined): void => {
  const low_level = (z3_interface as { Z3?: Record<string, unknown> } | undefined)?.Z3
  if (low_level === undefined || low_level === null) {
    return
  }
  try {
    for (const name of Object.keys(low_level)) {
      if (typeof low_level[name] === 'function') {
        low_level[name] = () => {
          throw new Error('This Z3 instance has stopped working and was shut down')
        }
      }
    }
  } catch (error) {
    console.error('Unable to shut down the failed Z3 instance', error)
  }
}

const error_text = (error: unknown): string => String((error as { message?: unknown } | null | undefined)?.message ?? error)

class SolverInputTooLarge extends Error {
  constructor(bytes: number) {
    const megabytes = (n: number): string => (n / (1024 * 1024)).toFixed(0)
    super(`The solver input is too large for Z3 (${megabytes(bytes)} MB; the most is ${megabytes(MAX_SOLVER_INPUT_BYTES)} MB). Try fewer sentence letters or simpler constraints.`)
  }
}

// `reason` of the 'unknown' result of an attempt whose model failed the check.
const MODEL_CHECK_FAILED = 'model check failed'

export class WrappedSolver {
  private reinitialize_in_flight: Promise<void> | undefined
  // One context per Z3 instance, shared by every solve. z3-solver never frees
  // a context, so a context per solve exhausts Z3's fixed 2 GB heap after
  // roughly two hundred solves.
  private context: Context<'main'> | undefined
  // Z3 instances that have failed (a dead worker thread, corrupted memory)
  // and must not be used again.
  private failed = new WeakSet<object>()
  // Workers (and thread pools) whose errors are already reported to us.
  private watched = new WeakSet<object>()
  // Asynchronous Z3 calls on the current instance that have not returned.
  private calls_in_flight = 0
  private generation = 0
  // Ends the wait of the solve that is running, if any.
  private stop_solve: ((reason: StopReason) => void) | undefined
  // Set by a solve that answered at the time limit while Z3 was still busy:
  // done once Z3 has returned, or has been replaced because it did not.
  private settling: Promise<void> | undefined
  // Evaluations run one at a time.
  private evaluations: Promise<void> = Promise.resolve()
  // Solves that have not answered yet, and all solves started so far. An
  // evaluation does not run during a solve, and one that was still waiting
  // for its turn when a solve started is dropped.
  private solves_running = 0
  private solves_started = 0

  constructor(private z3_interface: Z3Interface | undefined, private readonly init: () => Promise<Z3Interface | undefined>) {
  }

  private get_context(z3_interface: Z3Interface): Context<'main'> {
    if (this.context === undefined) {
      this.context = z3_interface.Context('main')
      this.tactics = new Map()
    }
    return this.context
  }

  // A tactic retains solver parameters, including options omitted by the next
  // strategy. Only reuse it for the same combination of tactic and options.
  private tactics = new Map<string, Tactic<'main'>>()

  private make_solver(ctx: Context<'main'>, strategy: SolverStrategy) {
    if (strategy.tactic === 'qflra') return new ctx.Solver('QF_LRA')
    if (strategy.tactic === 'default') return new ctx.Solver('QF_NRA')
    const cache_key = JSON.stringify(strategy)
    if (strategy.tactic === 'pre-nlsat') {
      let tactic = this.tactics.get(cache_key)
      if (tactic === undefined) {
        const inner = strategy.params === undefined || Object.keys(strategy.params).length === 0
          ? 'qfnra-nlsat'
          : ctx.With('qfnra-nlsat', strategy.params)
        tactic = ctx.AndThen('simplify', 'propagate-values', 'solve-eqs', inner)
        this.tactics.set(cache_key, tactic)
      }
      return tactic.solver()
    }
    let tactic = this.tactics.get(cache_key)
    if (tactic === undefined) {
      tactic = new ctx.Tactic(strategy.tactic)
      this.tactics.set(cache_key, tactic)
    }
    const solver = tactic.solver()
    if (strategy.tactic === 'qfnra-nlsat') {
      for (const [name, value] of Object.entries(strategy.params ?? {})) solver.set(name, value)
    }
    return solver
  }

  private async reinitialize(): Promise<void> {
    if (this.reinitialize_in_flight !== undefined) {
      return await this.reinitialize_in_flight
    }

    const pending = (async () => {
      const old = this.z3_interface
      let fresh: Z3Interface | undefined
      try {
        fresh = await this.init()
      } finally {
        this.z3_interface = fresh
        this.context = undefined
        this.tactics.clear()
        if (fresh !== old) {
          this.generation++
          this.calls_in_flight = 0
          if (old !== undefined && !this.failed.has(old)) {
            // Also retire the old pool on a failed reload. After the threads
            // stop, release Z3's pending promise and ten-minute keep-alives.
            this.failed.add(old)
            disable_z3_instance(old)
            terminate_z3_threads(old)
            z3_module(old)?.async_cancel?.()
          }
        }
      }
    })()
    this.reinitialize_in_flight = pending
    try {
      await pending
    } finally {
      if (this.reinitialize_in_flight === pending) {
        this.reinitialize_in_flight = undefined
      }
    }
  }

  private track<T>(call: Promise<T>): Promise<T> {
    const generation = this.generation
    this.calls_in_flight++
    const returned = () => {
      if (generation === this.generation) {
        this.calls_in_flight--
      }
    }
    call.then(returned, returned)
    return call
  }

  // A worker thread of Z3 that dies (stack overflow, out of memory) reports
  // it only through its error event; the call it was running never returns.
  // Emscripten's own handler rethrows the error as an uncaught page error.
  private watch_workers(z3_interface: Z3Interface): void {
    const threads = z3_module(z3_interface)?.PThread
    if (threads === undefined) {
      return
    }
    const watch = (worker: Z3Worker | undefined): void => {
      if (worker === undefined || worker === null || this.watched.has(worker)) {
        return
      }
      this.watched.add(worker)
      worker.onerror = (event) => {
        this.z3_failed(z3_interface, error_text(event))
        // The failure is reported through the solve's result; in a browser
        // this keeps it from also arriving as an uncaught page error.
        try {
          (event as { preventDefault?: () => void } | null | undefined)?.preventDefault?.()
        } catch {
          // not an event that can be cancelled
        }
      }
    }
    try {
      for (const worker of [...(threads.runningWorkers ?? []), ...(threads.unusedWorkers ?? [])]) {
        watch(worker)
      }
      const load = threads.loadWasmModuleToWorker
      if (typeof load === 'function' && !this.watched.has(threads)) {
        // Workers created later are watched as soon as their handlers are set.
        this.watched.add(threads)
        threads.loadWasmModuleToWorker = (worker) => {
          const loading = load.call(threads, worker)
          watch(worker)
          return loading
        }
      }
    } catch (error) {
      console.error('Unable to watch the Z3 worker threads', error)
    }
  }

  // Records that a Z3 instance can no longer be used, ends the solve that is
  // waiting on it and loads a fresh instance. Returns the message to show.
  private z3_failed(z3_interface: Z3Interface, detail: string): string {
    const message = solver_failed_message(z3_failure_reason(detail) ?? `Z3 reported "${detail.length > 120 ? `${detail.slice(0, 120)}...` : detail}"`)
    if (this.failed.has(z3_interface)) {
      return message
    }
    this.failed.add(z3_interface)
    console.error('Z3 stopped working:', detail)
    if (z3_interface === this.z3_interface) {
      this.stop_solve?.({ kind: 'failed', message })
      // Its threads are of no use now. Stopping them and rejecting the call
      // they were running frees whatever else was waiting for it.
      terminate_z3_threads(z3_interface)
      try {
        z3_module(z3_interface)?.async_cancel?.(new Error(message))
      } catch (error) {
        console.error('Unable to end the pending Z3 call', error)
      }
    }
    // Nothing may call into it again, not even to free an object.
    disable_z3_instance(z3_interface)
    if (z3_interface === this.z3_interface) {
      void this.reinitialize().catch((error) => {
        console.error('Z3 reinitialization failed after a Z3 failure', error)
      })
    }
    return message
  }

  // The Z3 instance for a new solve. Waits for a reload that is in flight (a
  // solve on the old instance would never return once its threads are
  // stopped), and replaces an instance that has failed or that is still busy
  // with a call that was given up.
  private async usable_instance(): Promise<Z3Interface | undefined> {
    while (this.reinitialize_in_flight !== undefined || this.settling !== undefined) {
      await (this.reinitialize_in_flight ?? this.settling)?.catch(() => {})
    }
    let z3_interface = this.z3_interface
    if (z3_interface !== undefined && this.calls_in_flight > 0 && !this.failed.has(z3_interface)) {
      // An evaluation is still running: stop it. (The ones waiting for their
      // turn answer 'unavailable' at once now that a solve has started.)
      if (this.context !== undefined) {
        interrupt_z3(this.context)
      }
      const until = performance.now() + ABANDON_AFTER_INTERRUPT_MS
      while (this.calls_in_flight > 0 && performance.now() < until) {
        await sleep(10)
      }
    }
    if (z3_interface !== undefined && (this.failed.has(z3_interface) || this.calls_in_flight > 0)) {
      await this.reinitialize().catch((error) => {
        console.error('Z3 reinitialization failed', error)
      })
      z3_interface = this.z3_interface
      if (z3_interface !== undefined && this.failed.has(z3_interface)) {
        return undefined
      }
    }
    return z3_interface
  }

  // After a solve has answered at the time limit without waiting for Z3:
  // replaces the instance if the call has still not returned `wait_ms` later.
  private abandon_if_stuck(z3_interface: Z3Interface, call: Promise<unknown>, wait_ms: number): void {
    const settling: Promise<void> = (async () => {
      const returned = await Promise.race([call.then(() => true), sleep(wait_ms).then(() => false)])
      if (!returned && z3_interface === this.z3_interface) {
        console.error('Z3 did not stop at the time limit; loading a fresh instance')
        await this.reinitialize().catch((error) => {
          console.error('Z3 reinitialization failed after the time limit', error)
        })
      }
    })().finally(() => {
      if (this.settling === settling) {
        this.settling = undefined
      }
    })
    this.settling = settling
  }

  // The `evaluate` of a SAT result. The model lives in the Z3 instance that
  // found it, so it cannot be evaluated once that instance is replaced.
  private evaluator(
    z3_interface: Z3Interface,
    ctx: Context<'main'>,
    model: Model<'main'>,
    state_values?: StateValues<'main'>,
  ) {
    return (tt: TruthTable, c_or_re: ConstraintOrRealExpr, options?: { limit_ms?: number, keep_unevaluated?: boolean }): Promise<FancyEvaluatorOutput> => {
      const limit_ms = options?.limit_ms ?? EVALUATE_LIMIT_MS
      const asked_at_solve = this.solves_started
      // The model is gone with its Z3 instance.
      const gone = (): boolean => this.z3_interface !== z3_interface || this.context !== ctx || this.failed.has(z3_interface)
      // A solve has the solver now, or has started since this was asked for.
      // Its Z3 calls must not be mixed with (or interrupted by) an evaluation.
      const superseded = (): boolean => this.solves_running > 0 || this.solves_started !== asked_at_solve
      const run = async (): Promise<FancyEvaluatorOutput> => {
        if (gone() || superseded()) {
          return not_evaluated('unavailable', limit_ms)
        }
        if (this.calls_in_flight > 0) {
          // Z3 is still busy with a call that an earlier evaluation stopped
          // waiting for. Interrupt it again and wait for it; the instance and
          // this model are still good.
          interrupt_z3(ctx)
          const until = performance.now() + limit_ms
          while (this.calls_in_flight > 0 && performance.now() < until && !gone() && !superseded()) {
            await sleep(10)
          }
          if (gone() || superseded()) {
            return not_evaluated('unavailable', limit_ms)
          } else if (this.calls_in_flight > 0) {
            return not_evaluated('timeout', limit_ms)
          }
        }
        // Stop waiting if the interrupt at the limit does not bring Z3 back.
        let give_up: ReturnType<typeof setTimeout> | undefined
        const gave_up = new Promise<never>((_, reject) => {
          give_up = setTimeout(() => reject(new Z3Interrupted()), limit_ms + LIMIT_SETTLE_MS)
        })
        gave_up.catch(() => {})
        const guard: Z3CallGuard = (call) => {
          if (superseded()) {
            throw new Z3Interrupted()
          }
          this.watch_workers(z3_interface)
          return Promise.race([this.track(call()), gave_up])
        }
        try {
          return await fancy_evaluate_constraint_or_real_expr(ctx, model, tt, c_or_re, state_values, { limit_ms, guard, keep_unevaluated: options?.keep_unevaluated, api: z3_interface.Z3 })
        } catch (error) {
          if (this.failed.has(z3_interface) || this.z3_interface !== z3_interface) {
            return not_evaluated('unavailable', limit_ms)
          }
          throw error
        } finally {
          clearTimeout(give_up)
        }
      }
      const result = this.evaluations.then(run)
      this.evaluations = result.then(() => {}, () => {})
      return result
    }
  }

  /**
   * `attempts` are tried first, each for its own short time, and the first
   * SAT or UNSAT answer is returned; then `smtlib_string` gets the rest of
   * `timeout_ms`. The attempts whose times are scaled use at most
   * PORTFOLIO_SHARE of the limit between them.
   *
   * The solve ends itself, whatever Z3 does:
   * - when the time limit runs out, with { status: 'unknown', reason:
   *   'timeout' } within about half a second: Z3 is interrupted, and if it
   *   has not returned a second later that instance is replaced;
   * - when Z3 itself fails (a worker thread dies, memory is corrupted), with
   *   { status: 'exception' } and a message that starts with
   *   SOLVER_FAILED_PREFIX; a fresh instance is loaded. If that happened in a
   *   short attempt, `smtlib_string` is still tried on the fresh instance;
   * - when the caller aborts, with { status: 'cancelled' }.
   * Working out the model's exact values after SAT counts against the limit.
   */
  async solve(
    smtlib_string: string,
    timeout_ms: number,
    abort_signal?: AbortSignal,
    cancel_fallback?: () => Promise<undefined>,
    attempts: readonly SolverAttempt[] = [],
    fallback_lift: ModelLift = { kind: 'direct' },
    options: SolveOptions = {},
  ): Promise<WrappedSolverResult> {
    // Set by on_cancel so that on_slow_cancel never loads a second Z3 instance.
    let cancel_reinitialization: Promise<void> | undefined

    // From here on evaluations of earlier models stand back (see evaluator).
    this.solves_started++
    this.solves_running++

    const started = options.started ?? performance.now()
    const time_left = (): number => timeout_ms - (performance.now() - started)
    // Set when Z3 answered SAT but the model's values were not ready in time.
    let found_sat = false
    const timed_out = (): WrappedSolverResult =>
      found_sat ? { status: 'unknown', reason: 'timeout', found_sat: true } : { status: 'unknown', reason: 'timeout' }
    // Lifts that have already proved too slow in this solve.
    const slow_lifts = new Set<ModelLift>()
    // Set when a model failed options.check_model. Something in the plan is
    // then known to be wrong, so no other input but the classic one is
    // trusted either (an UNSAT answer cannot be checked): the classic input
    // decides.
    let plan_distrusted = false

    // Runs `steps` and then the fallback input on one Z3 instance. 'retry'
    // means that instance failed during a short attempt.
    const run_on = async (z3_interface: Z3Interface, steps: readonly SolverAttempt[], may_retry: boolean, abort_signal?: AbortSignal): Promise<WrappedSolverResult | 'retry'> => {
      const ctx = this.get_context(z3_interface)

      let stop: (reason: StopReason) => void = () => {}
      const stopped = new Promise<never>((_, reject) => {
        stop = (reason) => reject(new SolveStopped(reason))
      })
      stopped.catch(() => {})
      this.stop_solve = stop

      // Every asynchronous Z3 call of this solve goes through `guard`, so
      // that the solve can stop waiting for a call that will not return.
      let call_in_flight: Promise<void> | undefined
      const guard: Z3CallGuard = (call) => {
        if (time_left() <= -LIMIT_GRACE_MS) {
          throw new SolveStopped({ kind: 'timeout' })
        }
        this.watch_workers(z3_interface)
        const running = this.track(call())
        const returned: Promise<void> = running.then(() => {}, () => {}).then(() => {
          if (call_in_flight === returned) {
            call_in_flight = undefined
          }
        })
        call_in_flight = returned
        return Promise.race([running, stopped])
      }

      const on_abort = () => {
        interrupt_z3(ctx)
      }
      abort_signal?.addEventListener('abort', on_abort)

      // The time limit: interrupt Z3, and answer without it if it does not
      // return. Z3's own timeout normally answers first.
      let settle_timer: ReturnType<typeof setTimeout> | undefined
      const limit_timer = setTimeout(() => {
        interrupt_z3(ctx)
        settle_timer = setTimeout(() => {
          const call = call_in_flight
          interrupt_z3(ctx)
          stop({ kind: 'timeout' })
          if (call !== undefined) {
            this.abandon_if_stuck(z3_interface, call, ABANDON_AFTER_INTERRUPT_MS - LIMIT_SETTLE_MS)
          }
        }, LIMIT_SETTLE_MS)
      }, Math.max(0, time_left()) + LIMIT_GRACE_MS)

      // One attempt: a fresh solver for this input and strategy. A short
      // attempt is also interrupted if Z3 overruns its time limit, which
      // the smt strategy can do by seconds. `last` is set when no other
      // input follows; `checked` when the model must pass options.check_model.
      const attempt = async (
        input: string,
        strategy: SolverStrategy,
        ms: number,
        backstop: boolean,
        lift: ModelLift,
        accept: AttemptAccept,
        last: boolean,
        checked: boolean,
      ): Promise<WrappedSolverResult> => {
        const bytes = solver_input_bytes(input)
        if (bytes > MAX_SOLVER_INPUT_BYTES) {
          throw new SolverInputTooLarge(bytes)
        }
        // Even solver construction and option setting can trap after a
        // previous WASM failure. Never try another tactic on a dead heap.
        const solver = (() => {
          try {
            return this.make_solver(ctx, strategy)
          } catch (error) {
            if (z3_failure_reason(error) !== undefined) {
              throw new SolveStopped({ kind: 'failed', message: this.z3_failed(z3_interface, error_text(error)) })
            }
            throw error
          }
        })()
        // The model holds its own reference, so the solver can be freed as
        // soon as this attempt is over, unless Z3 may still be using it.
        let check_returned = true
        // Set when this attempt ended while its check was still running.
        let release_when_returned = false
        const release_solver = () => {
          // No call into an instance that has failed returns for certain.
          if (this.failed.has(z3_interface)) {
            return
          }
          try {
            solver.release()
          } catch (error) {
            if (z3_failure_reason(error) !== undefined) {
              throw new SolveStopped({ kind: 'failed', message: this.z3_failed(z3_interface, error_text(error)) })
            }
            console.error('Unable to release the Z3 solver', error)
          }
        }
        try {
          solver.set('timeout', ms)
          solver.fromString(input)
        } catch (e: unknown) {
          if (z3_failure_reason(e) !== undefined) {
            // Z3 aborted on this thread (out of memory or stack while reading
            // the input). The solver is not released: see release_solver.
            throw new SolveStopped({ kind: 'failed', message: this.z3_failed(z3_interface, error_text(e)) })
          }
          release_solver()
          console.error('smtlib_lines:\n', input.length > 10_000 ? `${input.slice(0, 10_000)}... (${input.length} characters)` : input)
          throw e
        }

        const overrun = backstop ? setTimeout(() => interrupt_z3(ctx), ms + BACKSTOP_MS) : undefined
        let model_timer: ReturnType<typeof setTimeout> | undefined
        let reading_model = false
        try {
          const result = await guard(() => {
            check_returned = false
            return solver.check().finally(() => {
              check_returned = true
              // Not on an instance that was replaced meanwhile: its threads
              // were stopped, possibly in the middle of this very call.
              if (release_when_returned && this.z3_interface === z3_interface) {
                release_solver()
              }
            })
          })
          clearTimeout(overrun)
          if (result === 'sat') {
            if (accept === 'unsat-only') return { status: 'unknown' }
            const model = solver.model()
            // Working out the exact values counts against the time limit. An
            // attempt that is not the last may use only part of what is left,
            // so that a slow one leaves time for the other inputs.
            reading_model = true
            if (!last) {
              model_timer = setTimeout(() => interrupt_z3(ctx), Math.max(1, time_left() * MODEL_SHARE))
            }
            // An interrupt that arrived as the check ended (the backstop
            // above) would make the synchronous `model.eval` calls fail.
            await clear_pending_interrupt(ctx, guard)
            let state_assignments: Record<number, ModelAssignmentOutput>
            let state_values: StateValues<'main'> | undefined
            if (lift.kind === 'reduced') {
              const lifted = await lift_reduced_model(ctx, model, lift, guard, z3_interface.Z3)
              state_assignments = lifted.state_assignments
              state_values = lifted.state_values
            } else {
              state_assignments = await model_to_assignments(ctx, model, guard, z3_interface.Z3)
            }
            clearTimeout(model_timer)
            reading_model = false
            if (checked && options.check_model !== undefined) {
              const variable = (id: string): ModelAssignmentOutput | undefined => {
                try {
                  return parse_to_assignment(parse_s(model.eval(ctx.Const(real_variable_id(id), ctx.Real.sort()), true).sexpr()))
                } catch {
                  return undefined
                }
              }
              if (options.check_model(state_assignments, variable) === false) {
                // Never shown as SAT: the next input decides.
                console.error('Discarding a model that does not satisfy the constraints. Solver strategy:', strategy, 'input:\n', input.length > 10_000 ? `${input.slice(0, 10_000)}...` : input)
                return { status: 'unknown', reason: MODEL_CHECK_FAILED }
              }
            }
            return { status: 'sat', evaluate: this.evaluator(z3_interface, ctx, model, state_values), state_assignments, variable_assignments: {} }
          } else if (result === 'unsat') {
            if (accept === 'sat-only') return { status: 'unknown' }
            return { status: 'unsat' }
          } else if (result === 'unknown') {
            let reason: string | undefined
            try {
              reason = solver.reasonUnknown()
            } catch (error) {
              if (z3_failure_reason(error) !== undefined) throw error
              reason = undefined
            }
            return reason === undefined ? { status: 'unknown' } : { status: 'unknown', reason }
          } else {
            return { status: result }
          }
        } catch (e: unknown) {
          if (e instanceof SolveStopped) {
            if (reading_model && e.reason.kind === 'timeout') found_sat = true
            throw e
          }
          if (e instanceof Z3Interrupted || (reading_model && z3_failure_reason(e) === undefined && is_interruption(ctx, e))) {
            // The model's values were not ready in time: the time limit, a
            // cancel, or this attempt's share of the time ended the work.
            found_sat = true
            if (!last) slow_lifts.add(lift)
            return { status: 'unknown', reason: 'timeout' }
          }
          const message = error_text(e)
          if (z3_failure_reason(e) !== undefined) {
            // Z3 itself died (typically it ran out of memory on a very hard
            // problem). That instance cannot be used again, so a fresh one is
            // loaded; otherwise every later solve would fail until a page reload.
            throw new SolveStopped({ kind: 'failed', message: this.z3_failed(z3_interface, message) })
          }
          return { status: 'exception', message }
        } finally {
          clearTimeout(overrun)
          clearTimeout(model_timer)
          if (check_returned) {
            release_solver()
          } else {
            release_when_returned = true
          }
        }
      }

      const planned = steps.reduce((total, step) => total + (step.full_budget || step.remaining_share !== undefined ? 0 : step.ms), 0)
      const scale = planned === 0 ? 1 : Math.min(1, PORTFOLIO_SHARE * timeout_ms / planned)
      // Time the scaled attempts have used, to hold them to their share. This
      // includes the time an attempt spent working out the values of a model
      // it found (at most MODEL_SHARE of the time then left): after one slow
      // model the remaining short attempts are skipped and the next input
      // with a full budget, in the end the classic one, gets the time.
      let scaled_used_ms = 0
      let in_fallback = false
      try {
        for (const step of steps) {
          if (plan_distrusted) break
          if (abort_signal?.aborted) return { status: 'cancelled' }
          const remaining = time_left()
          if (remaining <= 0) return timed_out()
          if (step.lift !== undefined && slow_lifts.has(step.lift)) continue
          const scaled = !step.full_budget && step.remaining_share === undefined
          // An attempt costs a tenth of a second or more however short its
          // own limit is, so the nominal times alone do not keep the share.
          if (scaled && scaled_used_ms >= PORTFOLIO_SHARE * timeout_ms) continue
          const slice_ms = step.full_budget
            ? Math.max(1, Math.round(remaining))
            : step.remaining_share !== undefined
              ? Math.min(Math.max(1, Math.round(remaining * step.remaining_share)), step.ms)
              : Math.min(Math.max(1, Math.round(remaining)), Math.max(MIN_ATTEMPT_MS, Math.round(step.ms * scale)))
          let result: WrappedSolverResult
          const step_started = performance.now()
          try {
            if (step.unsat_branches !== undefined && step.unsat_branches.length > 0) {
              const group_started = performance.now()
              result = { status: 'unsat' }
              for (let bi = 0; bi < step.unsat_branches.length; bi++) {
                if (abort_signal?.aborted) return { status: 'cancelled' }
                const left_ms = slice_ms - (performance.now() - group_started)
                if (left_ms <= 0) {
                  result = { status: 'unknown', reason: 'timeout' }
                  break
                }
                const branch_ms = Math.max(1, Math.floor(left_ms / (step.unsat_branches.length - bi)))
                const br = await attempt(step.unsat_branches[bi], step.strategy, branch_ms, true, { kind: 'direct' }, 'unsat-only', false, false)
                if (br.status !== 'unsat') {
                  result = br
                  break
                }
              }
            } else {
              result = await attempt(step.smtlib, step.strategy, slice_ms, !step.full_budget, step.lift ?? { kind: 'direct' }, step.accept ?? 'both', false, true)
            }
          } catch (error) {
            if (error instanceof SolveStopped) throw error
            // An alternative input that Z3 cannot read, or that is too large
            // for it, is skipped.
            console.error('Skipping a solver attempt', error)
            continue
          } finally {
            if (scaled) scaled_used_ms += performance.now() - step_started
          }
          if (result.status === 'sat' || result.status === 'unsat') return result
          if (result.status === 'unknown' && result.reason === MODEL_CHECK_FAILED) plan_distrusted = true
        }

        // The fallback input gets the rest of the time. When it is not the
        // classic input, the classic input follows if its model fails the
        // check or Z3 cannot take it; and the classic input alone is used
        // once a model has failed the check.
        in_fallback = true
        const fallbacks: [string, ModelLift, boolean][] = options.classic_input === undefined
          ? [[smtlib_string, fallback_lift, false]]
          : plan_distrusted
            ? [[options.classic_input, { kind: 'direct' }, false]]
            : [[smtlib_string, fallback_lift, true], [options.classic_input, { kind: 'direct' }, false]]
        let result: WrappedSolverResult = timed_out()
        for (const [input, lift, checked] of fallbacks) {
          if (abort_signal?.aborted) return { status: 'cancelled' }
          const remaining = time_left()
          if (remaining <= 0) return timed_out()
          try {
            result = await attempt(input, { tactic: 'default' }, Math.max(1, Math.round(remaining)), false, lift, 'both', true, checked)
          } catch (error) {
            if (error instanceof SolveStopped) throw error
            result = { status: 'exception', message: error_text(error) }
          }
          if (result.status !== 'exception' && !(result.status === 'unknown' && result.reason === MODEL_CHECK_FAILED)) break
        }
        if (abort_signal?.aborted) return { status: 'cancelled' }
        // 'unknown' at (or within a moment of) the limit is the time limit,
        // whether Z3's own timeout or the interrupt above ended the check.
        if (result.status === 'unknown' && time_left() <= 250) return timed_out()
        return result
      } catch (error) {
        if (!(error instanceof SolveStopped)) throw error
        const reason = error.reason
        if (abort_signal?.aborted || reason.kind === 'replaced') return { status: 'cancelled' }
        if (reason.kind === 'timeout') return timed_out()
        // Z3 failed. After a short attempt, the fallback input still gets
        // its turn on the fresh instance.
        return may_retry && !in_fallback && time_left() > 0 ? 'retry' : { status: 'exception', message: reason.message }
      } finally {
        clearTimeout(limit_timer)
        clearTimeout(settle_timer)
        abort_signal?.removeEventListener('abort', on_abort)
        if (this.stop_solve === stop) {
          this.stop_solve = undefined
        }
      }
    }

    // On cancel, attempt interrupt.
    // If the interrupt succeeds within a certain timeout, resolve with a 'cancel' status.
    // If the interrupt does NOT succeed within the timeout, resolve anyway with a 'cancel' status.
    // Otherwise everything else should resolve normally.
    return await run_solve_cancel_logic<WrappedSolverResult>(
      async (abort_signal?: AbortSignal): Promise<WrappedSolverResult> => {  // on_run
        try {
          let steps = attempts
          for (let round = 0; ; round++) {
            // Waiting for a reload also counts against the time limit.
            let late_timer: ReturnType<typeof setTimeout> | undefined
            const z3_interface = await Promise.race([
              this.usable_instance(),
              new Promise<'late'>((resolve) => {
                late_timer = setTimeout(() => resolve('late'), Math.max(0, time_left()) + LIMIT_SETTLE_MS)
              }),
            ]).finally(() => clearTimeout(late_timer))
            if (abort_signal?.aborted) return { status: 'cancelled' }
            if (z3_interface === 'late') return timed_out()
            if (z3_interface === undefined) {
              return { status: 'exception', message: 'Z3 is not loaded. Reload the page.' }
            }
            const outcome = await run_on(z3_interface, steps, round === 0, abort_signal)
            if (outcome !== 'retry') return outcome
            steps = []
          }
        } catch (error) {
          return { status: 'exception', message: error_text(error) }
        }
      },
      async () => {  // on_cancel
        // Reinitialize Z3 after any cancel - the context may be in a bad state after interrupt
        const before = this.z3_interface
        cancel_reinitialization = this.reinitialize()
        await cancel_reinitialization
        if (this.z3_interface !== before) {
          // The old instance's threads are stopped now, so a call that the
          // interrupt did not reach can never return: stop waiting for it.
          this.stop_solve?.({ kind: 'replaced' })
        }
        return { status: 'cancelled' }
      },
      async () => {  // on_slow_cancel
        await cancel_fallback?.()
        // on_cancel has already started loading a fresh Z3 instance. Reuse
        // that reload (finished or not) and do not make the cancellation
        // result wait for it.
        void (cancel_reinitialization ?? this.reinitialize()).catch((error) => {
          console.error('Z3 reinitialization failed after cancellation', error)
        })
        return { status: 'cancelled' }
      },
      4000,  // milliseconds of waiting for a clean interrupt before the slow cancel
      abort_signal,
    ).finally(() => {
      this.solves_running--
    })
  }
}

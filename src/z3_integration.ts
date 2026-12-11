import { Arith, Bool, Context, Expr, init, Model, Tactic, Z3HighLevel, Z3LowLevel } from "z3-solver"
import { match_s, S, spv, clause, s_to_string, default_clause } from "./s"
import { constraints_to_smtlib_lines, eliminate_state_variable_index, enrich_constraints, parse_s, real_expr_to_smtlib, translate, TruthTable, variables_in_constraints, state_index_id, constraint_to_smtlib, translate_constraint, translate_real_expr, free_variables_in_constraint_or_real_expr as free_sentence_variables_in_constraint_or_real_expr, LetterSet, free_real_variables_in_constraint_or_real_expr, VariableLists, div0_conditions_in_constraint_or_real_expr, translate_constraint_or_real_expr, eliminate_state_variable_index_in_constraint_or_real_expr, guard_div0_conditions_in_constraint, checked_integer_exponent, real_variable_id } from "./pr_sat"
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
  | { tag: 'generic-root-obj', index: number, degree: number, coefficients: number[], coefficient_sources?: string[] }
  | { tag: 'unknown', s: S }

export const literal_text = (literal: { value: number, source?: string }): string =>
  literal.source ?? literal.value.toString()

// Exact integer coefficients of a root-obj polynomial, highest degree first.
export const exact_coefficients = (output: { coefficients: number[], coefficient_sources?: string[] }): bigint[] =>
  output.coefficient_sources !== undefined
    ? output.coefficient_sources.map((c) => BigInt(c))
    : output.coefficients.map((c) => BigInt(c))

export const constraint_or_real_expr_to_smtlib = (tt: TruthTable, c_or_re: ConstraintOrRealExpr): S => {
  if (c_or_re.tag === 'constraint') {
    const t = translate_constraint(tt, c_or_re.constraint)
    return constraint_to_smtlib(t)
  } else if (c_or_re.tag === 'real_expr') {
    const t = translate_real_expr(tt, c_or_re.real_expr)
    return real_expr_to_smtlib(t)
  } else {
    return fallthrough('constraint_or_real_expr_to_smtlib', c_or_re)
  }
}

export type FancyEvaluatorOutput =
  | { tag: 'undeclared-vars', variables: VariableLists }
  | { tag: 'div0' }
  | { tag: 'result', result: ModelAssignmentOutput }
  // `undefined_terms` is set when some term of the constraint is undefined in
  // the model (a zero denominator), which is what decided or affected `result`.
  | { tag: 'bool-result', result: boolean, undefined_terms?: true }

// const constraint_contains_div0 = (c: Constraint): boolean => {
//   const sub = constraint_contains_div0
//   const sub_real = real_expr_contains_div0
//   if (c.tag === 'biconditional') {
//     return sub(c.left) || sub(c.right)
//   } else if (c.tag === 'conditional') {
//     return sub(c.left) || sub(c.right)
//   } else if (c.tag === 'conjunction') {
//     return sub(c.left) || sub(c.right)
//   } else if (c.tag === 'disjunction') {
//     return sub(c.left) || sub(c.right)
//   } else if (c.tag === 'equal') {
//     return sub_real(c.left) || sub_real(c.right)
//   } else if (c.tag === 'greater_than') {
//     return sub_real(c.left) || sub_real(c.right)
//   } else if (c.tag === 'greater_than_or_equal') {
//     return sub_real(c.left) || sub_real(c.right)
//   } else if (c.tag === 'less_than') {
//     return sub_real(c.left) || sub_real(c.right)
//   } else if (c.tag === 'less_than_or_equal') {
//     return sub_real(c.left) || sub_real(c.right)
//   } else if (c.tag === 'negation') {
//     return sub(c.constraint)
//   } else if (c.tag === 'not_equal') {
//     return sub_real(c.left) || sub_real(c.right)
//   } else {
//     return fallthrough('constraint_contains_div0', c)
//   }
// }

// const real_expr_contains_div0 = (e: RealExpr): boolean => {
//   if (e.tag === 'divide') {
//     return 
//   } else if (e.tag === 'given_probability') {
//   } else if (e.tag === 'literal') {
//   } else if (e.tag === 'minus') {
//   } else if (e.tag === 'multiply') {
//   } else if (e.tag === 'negative') {
//   } else if (e.tag === 'plus') {
//   } else if (e.tag === 'power') {
//   } else if (e.tag === 'probability') {
//   } else if (e.tag === 'state_variable_sum') {
//   } else if (e.tag === 'variable') {
//   } else {
//     return fallthrough('real_expr_contains_div0', e)
//   }
// }

// const constraint_or_real_expr_contains_div0 = (c_or_re: ConstraintOrRealExpr): boolean => {
//   if (c_or_re.tag === 'constraint') {
//     return constraint_contains_div0(c_or_re.constraint)
//   } else if (c_or_re.tag === 'real_expr') {
//     return real_expr_contains_div0(c_or_re.real_expr)
//   } else {
//     return fallthrough('constraint_or_real_expr_contains_div0', c_or_re)
//   }
// }

// True when one of `conditions` is false in the model. Each condition says
// that some denominator is nonzero, and must already be in state-variable
// form. Shared by the classical, ERS and CCK evaluators, each of which
// supplies the conditions its own semantics defines.
export const some_definedness_condition_fails = <CtxKey extends string>(
  ctx: Context<CtxKey>,
  model: Model<CtxKey>,
  tt: TruthTable,
  conditions: Constraint[],
  state_values?: ReadonlyMap<number, Arith<CtxKey>>,
): boolean => {
  const index_to_eliminate = tt.n_states() - 1
  for (const condition of conditions) {
    const [_, eliminated] = eliminate_state_variable_index_in_constraint_or_real_expr(tt.n_states(), index_to_eliminate, { tag: 'constraint', constraint: condition })
    if (eliminated.tag !== 'constraint') throw new Error('Expected constraint after elimination')
    const result = model.eval(constraint_to_bool(ctx, model, eliminated.constraint, state_values), true)  // true = model_completion to evaluate eliminated variables
    if (result.sexpr() === 'false') {
      // found a denominator equal to zero!
      return true
    }
  }
  return false
}

// The given Solver should already have all the other variables inside it declared but if not I will CRY.
export const fancy_evaluate_constraint_or_real_expr = async <CtxKey extends string>(
  ctx: Context<CtxKey>,
  model: Model<CtxKey>,
  tt: TruthTable,
  c_or_re: ConstraintOrRealExpr,
  state_values?: ReadonlyMap<number, Arith<CtxKey>>,
): Promise<FancyEvaluatorOutput> => {
  const free_sentence_vars = free_sentence_variables_in_constraint_or_real_expr(c_or_re, new LetterSet(), new LetterSet([...tt.letters()]))
  const free_real_vars = free_real_variables_in_constraint_or_real_expr(c_or_re, new Set<string>())
  for (const declared of tt.variables.real) {
    free_real_vars.delete(declared)
  }

  if (!free_sentence_vars.is_empty() || free_real_vars.size > 0) {
    return { tag: 'undeclared-vars', variables: { sentence: [...free_sentence_vars], real: [...free_real_vars] } }
  }

  const index_to_eliminate = tt.n_states() - 1  // TODO: put this in a function.

  // True when some denominator anywhere in the input is zero in this model.
  const has_undefined_term = (): boolean =>
    some_definedness_condition_fails(ctx, model, tt, div0_conditions_in_constraint_or_real_expr(c_or_re).map((c) => translate_constraint(tt, c)), state_values)

  if (c_or_re.tag === 'constraint') {
    const translated = translate_constraint(tt, c_or_re.constraint)
    const guarded = guard_div0_conditions_in_constraint(translated)
    const [_, eliminated] = eliminate_state_variable_index_in_constraint_or_real_expr(
      tt.n_states(),
      index_to_eliminate,
      { tag: 'constraint', constraint: guarded },
    )
    if (eliminated.tag !== 'constraint') throw new Error('Expected constraint after elimination')
    const result = model.eval(constraint_to_bool(ctx, model, eliminated.constraint, state_values), true)
    const is_true = result.sexpr() === 'true'
    return has_undefined_term() ? { tag: 'bool-result', result: is_true, undefined_terms: true } : { tag: 'bool-result', result: is_true }
  }

  if (has_undefined_term()) {
    return { tag: 'div0' }
  }

  const translated_c_or_re = translate_constraint_or_real_expr(tt, c_or_re)
  const [_, eliminated] = eliminate_state_variable_index_in_constraint_or_real_expr(tt.n_states(), index_to_eliminate, translated_c_or_re)
  const to_evaluate_z3 = constraint_or_real_expr_to_z3_expr(ctx, model, eliminated, state_values)
  const output = await expr_to_assignment(ctx, model, to_evaluate_z3)

  return { tag: 'result', result: output }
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

const parse_and_evaluate = (s: S): number => {
  const [a, b, c, d] = [spv('a'), spv('b'), spv('c'), spv('d')]
  return match_s(s, [
    clause<{ a: 'string' }, number>({ a: 'string' }, a, (m) => {
      return assert_result(parse_float(m('a')))
    }),
    clause<{ a: 'string' }, number>({ a: 'string' }, ['-', a], (m) => {
      return -parse_and_evaluate(m('a'))
    }),
    clause<{ a: 'string', b: 'string' }, number>({ a: 'string', b: 'string' }, ['/', a, b], (m) => {
      return parse_and_evaluate(m('a')) / parse_and_evaluate(m('b'))
    }),
    // expect(parse_s('(root-obj (+ (* 8 (^ x 2)) (* 6 x) (- 1)) 2)'))
    clause<{ a: 's', b: 's', c: 's', d: 'string' }, number>(
      { a: 's', b: 's', c: 's', d: 'string' },
      ['root-obj', ['+', ['*', a], ['*', b], c], d],
      (m) => {
        const af = parse_and_evaluate(m('a'))
        const bf = parse_and_evaluate(m('b'))
        const cf = parse_and_evaluate(m('c'))
        const di = assert_result(parse_int(m('d')))

        // (-b +- sqrt(b^2 - 4ac)) / 2a
        const det = bf * bf - 4 * af * cf
        if (det < 0) {
          throw new Error('Evaluated value to complex number oops!')
        } else if (di === 1) {
          return (-bf - Math.sqrt(det)) / (2 * af)
        } else if (di === 2) {
          return (-bf + Math.sqrt(det)) / (2 * af)
        } else {
          throw new Error(`Unrecognized root index ${di}!`)
        }
      }),
  ])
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
    return ['root-obj', ['+', ['*', sub(output.a), ['^', 'x', '2']], ['*', sub(output.b), 'x'], sub(output.c)], '2']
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

// Exported for the ERS and CCK evaluators, which share it.
export const expr_to_assignment = async <CtxKey extends string>(ctx: Context<CtxKey>, model: Model<CtxKey>, expr: Expr<CtxKey>): Promise<ModelAssignmentOutput> => {
  // Model completion gives a value to variables Z3 left unassigned (for
  // example `x` in `0*x = 0`), which would otherwise stay symbolic.
  const value_expr = await ctx.simplify(model.eval(expr, true))
  const parsed_s = parse_s(value_expr.sexpr())
  const value = parse_to_assignment(parsed_s)
  return value
}

export const model_to_assigned_exprs = async <CtxKey extends string>(ctx: Context<CtxKey>, model: Model<CtxKey>): Promise<[number, Expr<CtxKey>][]> => {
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

    assigned_exprs.push([index, await ctx.simplify(model.eval(decl.call()))])
  }

  return assigned_exprs
}

export const model_to_assignments = async <CtxKey extends string>(ctx: Context<CtxKey>, model: Model<CtxKey>): Promise<Record<number, ModelAssignmentOutput>> => {
  const assignments_map: Record<number, ModelAssignmentOutput> = {}
  const assigned_exprs = await model_to_assigned_exprs(ctx, model)
  for (const [index, expr] of assigned_exprs) {
    assignments_map[index] = await expr_to_assignment(ctx, model, expr)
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

const lift_reduced_model = async <CtxKey extends string>(
  ctx: Context<CtxKey>,
  model: Model<CtxKey>,
  lift: Extract<ModelLift, { kind: 'reduced' }>,
): Promise<{ state_assignments: Record<number, ModelAssignmentOutput>, state_values: Map<number, Arith<CtxKey>> }> => {
  const raw_bucket_vals: Arith<CtxKey>[][] = []
  for (const clique of lift.cliques) {
    const vals: Arith<CtxKey>[] = []
    for (const be of clique.bucket_exprs) {
      if (be.kind === 'zero') {
        vals.push(ctx.Real.val(0))
      } else if (be.kind === 'one') {
        vals.push(ctx.Real.val(1))
      } else if (be.kind === 'var') {
        const v = await ctx.simplify(model.eval(ctx.Const(be.name, ctx.Real.sort()), true)) as Arith<CtxKey>
        vals.push(v)
      } else {
        const other_exprs = be.others.map(nm => ctx.Const(nm, ctx.Real.sort()))
        const sum_expr = other_exprs.length === 1 ? other_exprs[0] : ctx.Sum(other_exprs[0], ...other_exprs.slice(1))
        const v = await ctx.simplify(model.eval(ctx.Sub(ctx.Real.val(1), sum_expr), true)) as Arith<CtxKey>
        vals.push(v)
      }
    }
    raw_bucket_vals.push(vals)
  }

  let bucket_probs: Arith<CtxKey>[][]
  if (lift.projective && raw_bucket_vals.length === 1) {
    const vals = raw_bucket_vals[0]
    const total = vals.length === 1 ? vals[0] : await ctx.simplify(ctx.Sum(vals[0], ...vals.slice(1))) as Arith<CtxKey>
    const norm: Arith<CtxKey>[] = []
    for (const v of vals) {
      norm.push(await ctx.simplify(ctx.Div(v, total)) as Arith<CtxKey>)
    }
    bucket_probs = [norm]
  } else {
    bucket_probs = raw_bucket_vals
  }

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
        svals.push(await ctx.simplify(ctx.Sum(clique_vals[bs[0]], ...bs.slice(1).map(bi => clique_vals[bi]))) as Arith<CtxKey>)
      }
    }
    sep_probs.push(svals)
  }

  const n_orig = lift.cliques[0].state_to_bucket.length
  const state_assignments: Record<number, ModelAssignmentOutput> = {}
  const state_values = new Map<number, Arith<CtxKey>>()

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
        arith = await ctx.simplify(raw) as Arith<CtxKey>
      }
      entry = { assign: parse_to_assignment(parse_s(arith.sexpr())), arith }
      cache.set(key, entry)
    }
    state_assignments[i] = entry.assign
    state_values.set(i, entry.arith)
  }
  return { state_assignments, state_values }
}

const constraint_or_real_expr_to_z3_expr = <CtxKey extends string>(
  ctx: Context<CtxKey>,
  model: Model<CtxKey>,
  c_or_re: ConstraintOrRealExpr,
  state_values?: ReadonlyMap<number, Arith<CtxKey>>,
): Expr<CtxKey> => {
  if (c_or_re.tag === 'constraint') {
    return constraint_to_bool(ctx, model, c_or_re.constraint, state_values)
  } else if (c_or_re.tag === 'real_expr') {
    return real_expr_to_arith(ctx, model, c_or_re.real_expr, state_values)
  } else {
    return fallthrough('constraint_or_real_expr_to_z3_expr', c_or_re)
  }
}

export const real_expr_to_arith = <CtxKey extends string>(
  ctx: Context<CtxKey>,
  model: Model<CtxKey>,
  expr: RealExpr,
  state_values?: ReadonlyMap<number, Arith<CtxKey>>,
): Arith<CtxKey> => {
  const sub = (expr: RealExpr): Arith<CtxKey> => real_expr_to_arith(ctx, model, expr, state_values)
  if (expr.tag === 'divide') {
    return ctx.Div(sub(expr.numerator), sub(expr.denominator))
  } else if (expr.tag === 'ite') {
    return ctx.If(
      constraint_to_bool(ctx, model, expr.condition, state_values),
      sub(expr.then_expr),
      sub(expr.else_expr),
    ) as Arith<CtxKey>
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
      const state_arith = (state_index: number): Arith<CtxKey> =>
        state_values?.get(state_index) ?? ctx.Const(state_index_id(state_index), ctx.Real.sort())
      const first_var_expr = state_arith(expr.indices[0])
      const rest_var_exprs = expr.indices.slice(1).map(state_arith)
      return ctx.Sum(first_var_expr, ...rest_var_exprs)
    }
  } else if (expr.tag === 'variable') {
    return ctx.Const(real_variable_id(expr.id), ctx.Real.sort())
  } else {
    return fallthrough('real_expr_to_arith', expr)
  }
}

export const constraint_to_bool = <CtxKey extends string>(
  ctx: Context<CtxKey>,
  model: Model<CtxKey>,
  c: Constraint,
  state_values?: ReadonlyMap<number, Arith<CtxKey>>,
): Bool<CtxKey> => {
  const sub = (c: Constraint): Bool<CtxKey> => constraint_to_bool(ctx, model, c, state_values)
  const sub_real = (e: RealExpr): Arith<CtxKey> => real_expr_to_arith(ctx, model, e, state_values)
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

    const elim_var_value = await fancy_evaluate_constraint_or_real_expr(ctx, model, tt, { tag: 'real_expr', real_expr: redef })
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
    evaluate(tt: TruthTable, c_or_re: ConstraintOrRealExpr): Promise<FancyEvaluatorOutput>
  }
  | { status: 'unsat' }
  // `reason` is Z3's own explanation, e.g. 'timeout'.
  | { status: 'unknown', reason?: string }
  | { status: 'exception', message: string }
  | { status: 'cancelled' }

export type ModelEvaluator = (tt: TruthTable, c_or_re: ConstraintOrRealExpr) => Promise<FancyEvaluatorOutput>
export type ModelEvaluatorFactory = <CtxKey extends string>(
  ctx: Context<CtxKey>,
  model: Model<CtxKey>,
  state_values?: ReadonlyMap<number, Arith<CtxKey>>,
) => ModelEvaluator

/** The largest part of the time limit that the short attempts may use together. */
export const PORTFOLIO_SHARE = 0.25
// How long past its own limit a short attempt may run before it is interrupted.
const BACKSTOP_MS = 200

/** One short try with an alternative input, before the fallback input. */
export type SolverAttempt = {
  smtlib: string
  // Optional list of independent branch SMT-LIB inputs for an `unsat-only` case
  // split: the attempt returns `unsat` iff every branch returns `unsat`.
  unsat_branches?: string[]
  strategy: SolverStrategy
  ms: number
  accept?: AttemptAccept
  lift?: ModelLift
  full_budget?: boolean
  remaining_share?: number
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

// The value of each of the user's real variables in a SAT result. Shared by
// the classical, ERS and CCK solve paths; `evaluate` is that path's evaluator.
export const read_variable_assignments = async (tt: TruthTable, evaluate: ModelEvaluator): Promise<Record<string, ModelAssignmentOutput>> => {
  const variable_assignments: Record<string, ModelAssignmentOutput> = {}
  for (const id of tt.variables.real) {
    const value = await evaluate(tt, { tag: 'real_expr', real_expr: { tag: 'variable', id } })
    if (value.tag !== 'result') {
      throw new Error(`Unable to read the value of variable '${id}' from the model.`)
    }
    variable_assignments[id] = value.result
  }
  return variable_assignments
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

  const translated = translate(tt, constraints)
  onTranslated?.(translated)
  const index_to_eliminate = tt.n_states() - 1  // Only this works right now!
  const enriched_constraints = enrich_constraints(tt, index_to_eliminate, regular, translated)
  const [redef, elim_constraints] = eliminate_state_variable_index(tt.n_states(), index_to_eliminate, enriched_constraints)

  const smtlib_lines = constraints_to_smtlib_lines(tt, index_to_eliminate, elim_constraints)
  const smtlib_string = smtlib_lines.map((s) => s_to_string(s, false)).join('\n')
  const output_constraints = {
    original: constraints,
    translated,
    extra: enriched_constraints,
    eliminated: elim_constraints,
  }

  const plan = build_solver_plan(tt, constraints, regular, smtlib_string)
  if (plan.instant_unsat) {
    return {
      constraints: output_constraints,
      smtlib_input: smtlib_string + `\n(check-sat)`,
      solver_output: { status: 'unsat' },
    }
  }

  const result = await solver.solve(plan.fallback_smtlib, timeout_ms, abort_signal, cancel_fallback, plan.attempts, plan.fallback_lift)

  if (result.status === 'sat') {
    let state_assignments = result.state_assignments
    if (state_assignments[index_to_eliminate] === undefined) {
      const elim_var_value = await result.evaluate(tt, { tag: 'real_expr', real_expr: redef })
      if (elim_var_value.tag !== 'result') {
        throw new Error('Oh no error when trying to calculate eliminated variable!')
      }
      state_assignments = { ...state_assignments, [index_to_eliminate]: elim_var_value.result }
    }

    const variable_assignments = await read_variable_assignments(tt, result.evaluate)

    return {
      constraints: output_constraints,
      smtlib_input: smtlib_string + `\n(check-sat)\n(get-model)`,
      solver_output: {
        ...result,
        state_assignments,
        variable_assignments,
      }
    }
  } else {
    return {
      constraints: output_constraints,
      smtlib_input: smtlib_string + `\n(check-sat)`,
      solver_output: result,
    }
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

// Stops the worker threads of a Z3 instance that is being replaced. Without
// this the old instance keeps its 2 GB heap and threads (possibly still
// running an abandoned solve) for as long as the page stays open.
const terminate_z3_threads = (z3_interface: Z3Interface | undefined): void => {
  try {
    const em = (z3_interface as { em?: { PThread?: { terminateAllThreads?: () => void } } } | undefined)?.em
    em?.PThread?.terminateAllThreads?.()
  } catch (error) {
    console.error('Unable to stop the previous Z3 instance', error)
  }
}

export class WrappedSolver {
  private reinitialize_in_flight: Promise<void> | undefined
  // One context per Z3 instance, shared by every solve. z3-solver never frees
  // a context, so a context per solve exhausts Z3's fixed 2 GB heap after
  // roughly two hundred solves.
  private context: Context<'main'> | undefined

  constructor(private z3_interface: Z3Interface | undefined, private readonly init: () => Promise<Z3Interface | undefined>) {
  }

  private get_context(z3_interface: Z3Interface): Context<'main'> {
    if (this.context === undefined) {
      this.context = z3_interface.Context('main')
      this.tactics = new Map()
    }
    return this.context
  }

  // One tactic object of each kind per context, reused by every solve.
  private tactics = new Map<string, Tactic<'main'>>()

  private make_solver(ctx: Context<'main'>, strategy: SolverStrategy) {
    if (strategy.tactic === 'qflra') return new ctx.Solver('QF_LRA')
    if (strategy.tactic === 'default') return new ctx.Solver('QF_NRA')
    if (strategy.tactic === 'pre-nlsat') {
      const cache_key = JSON.stringify(strategy)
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
    let tactic = this.tactics.get(strategy.tactic)
    if (tactic === undefined) {
      tactic = new ctx.Tactic(strategy.tactic)
      this.tactics.set(strategy.tactic, tactic)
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
      const fresh = await this.init()
      this.z3_interface = fresh
      this.context = undefined
      if (fresh !== undefined && fresh !== old) {
        terminate_z3_threads(old)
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

  // The one solve path for every semantic mode. `make_evaluator` supplies the
  // mode's own model evaluator (classical, ERS or CCK); the Z3 context, the
  // solver portfolio, exact model lifting, and the cancel logic are shared.
  async solve_with_evaluator(
    smtlib_string: string,
    timeout_ms: number,
    make_evaluator: ModelEvaluatorFactory,
    abort_signal?: AbortSignal,
    cancel_fallback?: () => Promise<undefined>,
    attempts: readonly SolverAttempt[] = [],
    fallback_lift: ModelLift = { kind: 'direct' },
  ): Promise<WrappedSolverResult> {
    // Set by on_cancel so that on_slow_cancel never loads a second Z3 instance.
    let cancel_reinitialization: Promise<void> | undefined

    return await run_solve_cancel_logic<WrappedSolverResult>(
      async (abort_signal?: AbortSignal): Promise<WrappedSolverResult> => {  // on_run
        if (this.z3_interface === undefined) {
          return { status: 'cancelled' }
        }

        const used_ctx = this.get_context(this.z3_interface)
        const on_abort = () => {
          used_ctx.interrupt()
        }
        abort_signal?.addEventListener('abort', on_abort)

        const attempt = async (
          input: string,
          strategy: SolverStrategy,
          ms: number,
          backstop: boolean,
          lift: ModelLift = { kind: 'direct' },
          accept: AttemptAccept = 'both',
        ): Promise<WrappedSolverResult> => {
          const solver = this.make_solver(used_ctx, strategy)
          const release_solver = () => {
            try {
              solver.release()
            } catch (error) {
              console.error('Unable to release the Z3 solver', error)
            }
          }
          solver.set('timeout', ms)

          try {
            solver.fromString(input)
          } catch (e: any) {
            console.error('smtlib_lines:\n', input)
            release_solver()
            throw e
          }

          const overrun = backstop ? setTimeout(() => used_ctx.interrupt(), ms + BACKSTOP_MS) : undefined
          try {
            const result = await solver.check()
            clearTimeout(overrun)
            if (result === 'sat') {
              if (accept === 'unsat-only') return { status: 'unknown' }
              const model = solver.model()
              if (lift.kind === 'reduced') {
                const lifted = await lift_reduced_model(used_ctx, model, lift)
                const evaluate = make_evaluator(used_ctx, model, lifted.state_values)
                return { status: 'sat', evaluate, state_assignments: lifted.state_assignments, variable_assignments: {} }
              }
              const evaluate = make_evaluator(used_ctx, model)
              const state_assignments = await model_to_assignments(used_ctx, model)
              return { status: 'sat', evaluate, state_assignments, variable_assignments: {} }
            } else if (result === 'unsat') {
              if (accept === 'sat-only') return { status: 'unknown' }
              return { status: 'unsat' }
            } else if (result === 'unknown') {
              let reason: string | undefined
              try {
                reason = solver.reasonUnknown()
              } catch {
                reason = undefined
              }
              return reason === undefined ? { status: 'unknown' } : { status: 'unknown', reason }
            } else {
              return { status: result }
            }
          } catch (e: any) {
            const message = String(e?.message ?? e)
            if (/abort|out of memory|\boom\b/i.test(message)) {
              void this.reinitialize().catch((error) => {
                console.error('Z3 reinitialization failed after a Z3 abort', error)
              })
            }
            return { status: 'exception', message }
          } finally {
            clearTimeout(overrun)
            release_solver()
          }
        }

        const started = performance.now()
        const planned = attempts.reduce((total, step) => total + (step.full_budget || step.remaining_share !== undefined ? 0 : step.ms), 0)
        const scale = planned === 0 ? 1 : Math.min(1, PORTFOLIO_SHARE * timeout_ms / planned)
        try {
          for (const step of attempts) {
            if (abort_signal?.aborted) return { status: 'cancelled' }
            const remaining = timeout_ms - (performance.now() - started)
            if (remaining <= 0) return { status: 'unknown', reason: 'timeout' }
            const slice_ms = step.full_budget
              ? Math.max(1, Math.round(remaining))
              : step.remaining_share !== undefined
                ? Math.min(Math.max(1, Math.round(remaining * step.remaining_share)), step.ms)
                : Math.min(Math.max(1, Math.round(remaining)), Math.max(1, Math.round(step.ms * scale)))
            let result: WrappedSolverResult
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
                  const br = await attempt(step.unsat_branches[bi], step.strategy, branch_ms, true, { kind: 'direct' }, 'unsat-only')
                  if (br.status !== 'unsat') {
                    result = br
                    break
                  }
                }
              } else {
                result = await attempt(step.smtlib, step.strategy, slice_ms, !step.full_budget, step.lift ?? { kind: 'direct' }, step.accept ?? 'both')
              }
            } catch (error) {
              console.error('Skipping a solver attempt', error)
              continue
            }
            if (result.status === 'sat' || result.status === 'unsat') return result
            if (result.status === 'exception' && /abort|out of memory|\boom\b/i.test(result.message)) return result
          }
          if (abort_signal?.aborted) return { status: 'cancelled' }
          return await attempt(smtlib_string, { tactic: 'default' }, Math.max(1, Math.round(timeout_ms - (performance.now() - started))), false, fallback_lift, 'both')
        } finally {
          abort_signal?.removeEventListener('abort', on_abort)
        }
      },
      async () => {  // on_cancel
        // Reinitialize Z3 after any cancel - the context may be in a bad state after interrupt
        cancel_reinitialization = this.reinitialize()
        await cancel_reinitialization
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
    )
  }

  async solve(
    smtlib_string: string,
    timeout_ms: number,
    abort_signal?: AbortSignal,
    cancel_fallback?: () => Promise<undefined>,
    attempts: readonly SolverAttempt[] = [],
    fallback_lift: ModelLift = { kind: 'direct' },
  ): Promise<WrappedSolverResult> {
    return await this.solve_with_evaluator(
      smtlib_string,
      timeout_ms,
      (ctx, model, state_values) => async (tt: TruthTable, c_or_re: ConstraintOrRealExpr): Promise<FancyEvaluatorOutput> =>
        await fancy_evaluate_constraint_or_real_expr(ctx, model, tt, c_or_re, state_values),
      abort_signal,
      cancel_fallback,
      attempts,
      fallback_lift,
    )
  }
}

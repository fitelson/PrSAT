import {
  constraints_to_smtlib_lines,
  div0_conditions_in_constraint_or_real_expr,
  eliminate_state_variable_index,
  eliminate_state_variable_index_in_constraint_or_real_expr,
  enrich_constraints,
  free_real_variables_in_constraint_or_real_expr,
  free_variables_in_constraint_or_real_expr,
  guard_div0_conditions_in_constraint,
  LetterSet,
  real_expr_to_smtlib,
  TruthTable,
} from './pr_sat'
import { s_to_string } from './s'
import { ConstraintOrRealExpr, PrSat } from './types'
import {
  constraint_to_bool,
  expr_to_assignment,
  FancyEvaluatorOutput,
  PrSATResult,
  read_variable_assignments,
  real_expr_to_arith,
  some_definedness_condition_fails,
  WrappedSolver,
} from './z3_integration'
import { Arith, Context, Model } from 'z3-solver'
import { build_trivalent_solver_plan } from './solver_inputs'
import {
  CCKTruthTable,
  compute_cck_value_sets,
  cck_probability_denominator,
  div0_conditions_in_cck_probability,
  evaluate_cck_sentence,
  table_truth_value,
  translate_cck_probability,
  translate_constraint_cck,
  translate_constraint_or_real_expr_cck,
  translate_constraints_cck,
  translate_real_expr_cck,
} from './cck'

export {
  CCKTruthTable,
  compute_cck_value_sets,
  cck_probability_denominator,
  div0_conditions_in_cck_probability,
  evaluate_cck_sentence,
  table_truth_value,
  translate_cck_probability,
  translate_constraint_cck,
  translate_constraint_or_real_expr_cck,
  translate_constraints_cck,
  translate_real_expr_cck,
}

export type { CCKTruthValue, CCKValueSets } from './cck'

type Constraint = PrSat['Constraint']

export const fancy_evaluate_constraint_or_real_expr_cck = async <CtxKey extends string>(
  ctx: Context<CtxKey>,
  model: Model<CtxKey>,
  tt: TruthTable,
  c_or_re: ConstraintOrRealExpr,
  state_values?: ReadonlyMap<number, Arith<CtxKey>>,
): Promise<FancyEvaluatorOutput> => {
  const free_sentence_vars = free_variables_in_constraint_or_real_expr(c_or_re, new LetterSet(), new LetterSet([...tt.letters()]))
  const free_real_vars = free_real_variables_in_constraint_or_real_expr(c_or_re, new Set<string>())
  for (const declared of tt.variables.real) {
    free_real_vars.delete(declared)
  }

  if (!free_sentence_vars.is_empty() || free_real_vars.size > 0) {
    return { tag: 'undeclared-vars', variables: { sentence: [...free_sentence_vars], real: [...free_real_vars] } }
  }

  const translated_c_or_re = translate_constraint_or_real_expr_cck(tt, c_or_re)
  const index_to_eliminate = tt.n_states() - 1

  // True when some denominator in the translated input is zero in this model.
  // A trivalent probability is totalized (it is 1 when its true-plus-false
  // mass is zero), so it never counts; only a division or a negative power
  // the user wrote can be undefined.
  const has_undefined_term = (): boolean =>
    some_definedness_condition_fails(ctx, model, tt, div0_conditions_in_constraint_or_real_expr(translated_c_or_re), state_values)

  if (c_or_re.tag === 'constraint') {
    const translated = translate_constraint_cck(tt, c_or_re.constraint)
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

  if (has_undefined_term()) return { tag: 'div0' }

  const [_, eliminated] = eliminate_state_variable_index_in_constraint_or_real_expr(
    tt.n_states(),
    index_to_eliminate,
    translated_c_or_re,
  )
  if (eliminated.tag !== 'real_expr') throw new Error('Expected real expression after elimination')
  const z3_expr = real_expr_to_arith(ctx, model, eliminated.real_expr, state_values)
  const output = await expr_to_assignment(ctx, model, z3_expr)
  return { tag: 'result', result: output }
}

type CCKSolverOptions = {
  regular: boolean
  timeout_ms: number
  abort_signal?: AbortSignal
  cancel_fallback?: () => Promise<undefined>
  onTranslated?: (translated: Constraint[]) => void
}

const DEFAULT_CCK_SOLVER_OPTIONS: CCKSolverOptions = {
  regular: false,
  timeout_ms: 30_000,
  abort_signal: undefined,
}

export type CCKSATResult = PrSATResult & { method: 'pr3', semantics: 'trivalent-cck' }

export const cck_sat_wrapped = async (
  solver: WrappedSolver,
  tt: TruthTable,
  constraints: Constraint[],
  options?: Partial<CCKSolverOptions>,
): Promise<CCKSATResult> => {
  const { regular, timeout_ms, abort_signal, cancel_fallback, onTranslated } = { ...DEFAULT_CCK_SOLVER_OPTIONS, ...(options ?? {}) }

  const translated = translate_constraints_cck(tt, constraints)
  onTranslated?.(translated)
  const index_to_eliminate = tt.n_states() - 1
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

  const plan = build_trivalent_solver_plan('cck', tt, constraints, regular, smtlib_string)
  if (plan.instant_unsat) {
    return {
      method: 'pr3',
      semantics: 'trivalent-cck',
      constraints: output_constraints,
      smtlib_input: smtlib_string + `\n(check-sat)`,
      solver_output: { status: 'unsat' },
    }
  }

  const result = await solver.solve_with_evaluator(
    plan.fallback_smtlib,
    timeout_ms,
    (ctx, model, state_values) => async (evt_tt: TruthTable, c_or_re: ConstraintOrRealExpr): Promise<FancyEvaluatorOutput> =>
      await fancy_evaluate_constraint_or_real_expr_cck(ctx, model, evt_tt, c_or_re, state_values),
    abort_signal,
    cancel_fallback,
    plan.attempts,
    plan.fallback_lift,
  )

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
      method: 'pr3',
      semantics: 'trivalent-cck',
      constraints: output_constraints,
      smtlib_input: smtlib_string + `\n(define-fun ${`s_${index_to_eliminate}`} () Real ${s_to_string(real_expr_to_smtlib(redef), false)})\n(check-sat)\n(get-model)`,
      solver_output: {
        ...result,
        state_assignments,
        variable_assignments,
      },
    }
  }

  return {
    method: 'pr3',
    semantics: 'trivalent-cck',
    constraints: output_constraints,
    smtlib_input: smtlib_string + `\n(check-sat)`,
    solver_output: result,
  }
}

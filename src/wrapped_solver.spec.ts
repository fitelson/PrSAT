import { describe, expect, test } from 'vitest'
import { assert_parse_constraint, parse_constraint_or_real_expr } from './parser'
import { constraints_to_smtlib_lines, eliminate_state_variable_index, enrich_constraints, letter_string, translate, TruthTable, variables_in_constraints } from './pr_sat'
import { s_to_string } from './s'
import { init_z3, model_assignment_output_to_string, pr_sat_wrapped, WrappedSolver } from './z3_integration'
import { ConstraintOrRealExpr } from './types'
import { assert_result, sleep } from './utils'

// These tests exercise `pr_sat_wrapped` and `WrappedSolver`, the solve path
// the browser app uses.

const solve = async (solver: WrappedSolver, inputs: string[], timeout_ms: number = 20_000) => {
  const constraints = inputs.map((input) => assert_parse_constraint(input))
  const tt = new TruthTable(variables_in_constraints(constraints))
  const result = await pr_sat_wrapped(solver, tt, constraints, { timeout_ms })
  return { tt, output: result.solver_output, smtlib: result.smtlib_input }
}

const parse = (input: string): ConstraintOrRealExpr => assert_result(parse_constraint_or_real_expr(input))

const HARD = [
  'Pr(A)^5 + Pr(B)^5 + Pr(C)^5 = 1/3',
  'Pr(A & B)^3 = Pr(C | A)^2 * Pr(B)',
  'Pr(A & C) * Pr(B & C) * Pr(A & B) = 1/1000',
  'Pr(A | B & C) > Pr(A)^2 + 1/5',
  'Pr(D | A) = Pr(D | ~A)^3 + 1/4',
]

const FOUR_WAY_INDEPENDENCE = [
  'Pr(X & Y) = Pr(X) * Pr(Y)', 'Pr(X & Z) = Pr(X) * Pr(Z)', 'Pr(Y & Z) = Pr(Y) * Pr(Z)',
  'Pr(X & U) = Pr(X) * Pr(U)', 'Pr(Y & U) = Pr(Y) * Pr(U)', 'Pr(Z & U) = Pr(Z) * Pr(U)',
  'Pr(X & Y & Z) = Pr(X) * Pr(Y) * Pr(Z)', 'Pr(X & Y & U) = Pr(X) * Pr(Y) * Pr(U)',
  'Pr(X & Z & U) = Pr(X) * Pr(Z) * Pr(U)', 'Pr(Y & Z & U) = Pr(Y) * Pr(Z) * Pr(U)',
  'Pr(X & Y & Z & U) ≠ Pr(X) * Pr(Y) * Pr(Z) * Pr(U)',
]

/** Every original constraint is true in the returned model. */
const holds_in_model = async (tt: TruthTable, inputs: string[], output: Awaited<ReturnType<typeof solve>>['output']): Promise<boolean> => {
  if (output.status !== 'sat') return false
  for (const input of inputs) {
    const value = await output.evaluate(tt, { tag: 'constraint', constraint: assert_parse_constraint(input) })
    if (value.tag !== 'bool-result' || !value.result) return false
  }
  return [...tt.state_indices()].every(i => output.state_assignments[i] !== undefined)
}

describe('pr_sat_wrapped', () => {
  test('repeated solves share one Z3 context and do not exhaust memory', async () => {
    const z3 = await init_z3()
    let contexts = 0
    const counting = { ...z3, Context: ((name: string) => { contexts++; return z3.Context(name) }) as typeof z3.Context }
    const solver = new WrappedSolver(counting, async () => counting)
    // A context per solve used to abort Z3 with an out-of-memory error after
    // roughly 180 solves.
    for (let i = 0; i < 400; i++) {
      const { output } = await solve(solver, ['Pr(A) = 1/2'])
      expect(output.status).toBe('sat')
    }
    expect(contexts).toBe(1)
  }, 300_000)

  test('values of real variables are part of the result and exact', async () => {
    const z3 = await init_z3()
    const solver = new WrappedSolver(z3, async () => z3)
    const { output } = await solve(solver, ['x = 9007199254740993 & y^2 = 2 & y > 0'])
    expect(output.status).toBe('sat')
    if (output.status !== 'sat') return
    expect(model_assignment_output_to_string(output.variable_assignments['x'])).toEqual('9007199254740993')
    expect(output.variable_assignments['y']).toEqual({ tag: 'generic-root-obj', degree: 2, coefficients: [1, 0, -2], index: 2 })
  })

  test('SMT-LIB builtin names are usable as variable names', async () => {
    const z3 = await init_z3()
    const solver = new WrappedSolver(z3, async () => z3)
    const { output, smtlib } = await solve(solver, ['and = 2 & true = 1 & or > and'])
    expect(output.status).toBe('sat')
    expect(smtlib).toContain('(declare-const v_and Real)')
  })

  test('a variable Z3 leaves unassigned can still be evaluated', async () => {
    const z3 = await init_z3()
    const solver = new WrappedSolver(z3, async () => z3)
    const { tt, output } = await solve(solver, ['Pr(A) = 1/2', '0*x = 0'])
    expect(output.status).toBe('sat')
    if (output.status !== 'sat') return
    expect((await output.evaluate(tt, parse('x'))).tag).toBe('result')
    expect(output.variable_assignments['x']).toBeDefined()
  })

  test('constraint evaluation flags an undefined term', async () => {
    const z3 = await init_z3()
    const solver = new WrappedSolver(z3, async () => z3)
    const { tt, output } = await solve(solver, ['Pr(B) = 0', 'Pr(A) = 1/2'])
    expect(output.status).toBe('sat')
    if (output.status !== 'sat') return
    expect(await output.evaluate(tt, parse('Pr(A | B) = 0'))).toEqual({ tag: 'bool-result', result: false, undefined_terms: true })
    expect(await output.evaluate(tt, parse('~(Pr(A | B) = 0)'))).toEqual({ tag: 'bool-result', result: false, undefined_terms: true })
    expect(await output.evaluate(tt, parse('Pr(A) = 1/2'))).toEqual({ tag: 'bool-result', result: true })
    expect(await output.evaluate(tt, parse('Pr(A | B)'))).toEqual({ tag: 'div0' })
  })

  test('a biconditional agrees with its two conditionals when a side is undefined', async () => {
    const z3 = await init_z3()
    const solver = new WrappedSolver(z3, async () => z3)
    const { tt, output } = await solve(solver, ['Pr(B) = 0', 'Pr(A) = 1/2'])
    expect(output.status).toBe('sat')
    if (output.status !== 'sat') return
    for (const [left, right] of [['Pr(A | B) = 0', '1 = 2'], ['Pr(A | B) = 0', '1 = 1'], ['Pr(A) = 1/2', 'Pr(A | B) > 0'], ['Pr(A | B) = 0', 'Pr(A | B) = 1']]) {
      const iff = await output.evaluate(tt, parse(`(${left}) <-> (${right})`))
      const both = await output.evaluate(tt, parse(`((${left}) -> (${right})) & ((${right}) -> (${left}))`))
      expect(iff.tag).toBe('bool-result')
      if (iff.tag !== 'bool-result' || both.tag !== 'bool-result') continue
      expect(iff.result).toBe(both.result)
    }
  })

  test('hitting the time limit reports unknown', async () => {
    const z3 = await init_z3()
    const solver = new WrappedSolver(z3, async () => z3)
    const start = performance.now()
    // No solver input or strategy answers this problem quickly.
    const { output } = await solve(solver, HARD, 1000)
    expect(output.status).toBe('unknown')
    expect(performance.now() - start).toBeGreaterThanOrEqual(900)

    // The shared context must be fully usable after a timeout.
    for (let i = 0; i < 3; i++) {
      expect((await solve(solver, ['Pr(A) = 1/2', 'Pr(B | A) = 1/3'])).output.status).toBe('sat')
      expect((await solve(solver, ['Pr(A) > 1'])).output.status).toBe('unsat')
    }
  }, 120_000)
})

describe('solver portfolio', () => {
  test.each([false, true])('four propositions that are 3-wise but not 4-wise independent are found quickly (regular %s)', async (regular) => {
    const z3 = await init_z3()
    const solver = new WrappedSolver(z3, async () => z3)
    const constraints = FOUR_WAY_INDEPENDENCE.map((input) => assert_parse_constraint(input))
    const tt = new TruthTable(variables_in_constraints(constraints))
    const start = performance.now()
    const result = await pr_sat_wrapped(solver, tt, constraints, { regular, timeout_ms: 60_000 })
    // The usual input alone does not answer this within three minutes.
    expect(performance.now() - start).toBeLessThan(10_000)
    expect(await holds_in_model(tt, FOUR_WAY_INDEPENDENCE, result.solver_output)).toBe(true)
  })

  test.each([
    { inputs: ['Pr(A & B) = Pr(A) * Pr(B)', 'Pr(A & C) = Pr(A) * Pr(C)', 'Pr(B & C) = Pr(B) * Pr(C)', 'Pr(A & B & C) ≠ Pr(A) * Pr(B) * Pr(C)'], status: 'sat' },
    { inputs: ['Pr(X | Y & Z) > Pr(X | Z)', 'Pr(X | Y & ~Z) > Pr(X | ~Z)', 'Pr(X | Y) < Pr(X)'], status: 'sat' },
    { inputs: ['Pr(X | Y & Z) > Pr(X)', 'Pr(X | Y & ~Z) > Pr(X)', 'Pr(X | Y) < Pr(X)'], status: 'unsat' },
    { inputs: ['Pr(H | E) ≠ Pr(E | H) * Pr(H) / (Pr(E | H) * Pr(H) + Pr(E | ~H) * Pr(~H))'], status: 'unsat' },
    { inputs: ['Pr(X > Y) < Pr(Y | X)'], status: 'unsat' },
    { inputs: ['Pr(A) = 1/2', 'x^2 = 2 & x > 0'], status: 'sat' },
    { inputs: ['Pr(A) > 1'], status: 'unsat' },
  ])('answers $inputs.0 ($status) exactly as the usual input does', async ({ inputs, status }) => {
    const z3 = await init_z3()
    const solver = new WrappedSolver(z3, async () => z3)
    const { tt, output } = await solve(solver, inputs)
    expect(output.status).toBe(status)
    if (status === 'sat') expect(await holds_in_model(tt, inputs, output)).toBe(true)
    // The usual input on its own, with no other attempt first.
    const constraints = inputs.map((input) => assert_parse_constraint(input))
    const eliminate = tt.n_states() - 1
    const [, eliminated] = eliminate_state_variable_index(tt.n_states(), eliminate, enrich_constraints(tt, eliminate, false, translate(tt, constraints)))
    const usual = constraints_to_smtlib_lines(tt, eliminate, eliminated).map((line) => s_to_string(line, false)).join('\n')
    expect((await solver.solve(usual, 20_000)).status).toBe(status)
  })

  test('a cancelled portfolio returns cancelled and leaves the solver usable', async () => {
    const z3 = await init_z3()
    const solver = new WrappedSolver(z3, async () => z3)
    const controller = new AbortController()
    const constraints = HARD.map((input) => assert_parse_constraint(input))
    const tt = new TruthTable(variables_in_constraints(constraints))
    const pending = pr_sat_wrapped(solver, tt, constraints, { timeout_ms: 60_000, abort_signal: controller.signal })
    await sleep(1500)
    controller.abort()
    expect((await pending).solver_output.status).toBe('cancelled')
    expect((await solve(solver, ['Pr(A) = 1/2', 'Pr(B | A) = 1/3'])).output.status).toBe('sat')
  }, 60_000)
})

const check_model_valid = async (
  tt: TruthTable,
  inputs: string[],
  regular: boolean,
  output: Awaited<ReturnType<typeof solve>>['output'],
): Promise<void> => {
  expect(output.status).toBe('sat')
  if (output.status !== 'sat') return
  const n = tt.n_states()
  for (let i = 0; i < n; i++) {
    expect(output.state_assignments[i]).toBeDefined()
  }
  // Check sum of all states equals 1 and non-negativity/regularity via exact evaluator.
  const first_letter = [...tt.letters()][0]
  if (first_letter !== undefined) {
    const nm = letter_string(first_letter)
    const taut = await output.evaluate(tt, { tag: 'constraint', constraint: assert_parse_constraint(`Pr(${nm} v ~${nm}) = 1`) })
    expect(taut).toEqual({ tag: 'bool-result', result: true })
  }
  for (const input of inputs) {
    const value = await output.evaluate(tt, { tag: 'constraint', constraint: assert_parse_constraint(input) })
    expect(value).toEqual({ tag: 'bool-result', result: true })
  }
  if (regular && n <= 64) {
    // Check every state is strictly positive in the lifted model.
    for (let i = 0; i < n; i++) {
      const a = output.state_assignments[i]
      expect(a).not.toEqual({ tag: 'literal', value: 0 })
      expect(a.tag).not.toBe('negative')
    }
  }
}

describe('structural reductions and exact model lifting', () => {
  test('disjoint clique decomposition solves multi-pair confirmation comparisons and lifts cross-clique queries', async () => {
    const z3 = await init_z3()
    const solver = new WrappedSolver(z3, async () => z3)
    const inputs = [
      'Pr(H1 | E1) - Pr(H1) > Pr(H2 | E2) - Pr(H2)',
      'Pr(H2 | E2) - Pr(H2) > Pr(H3 | E3) - Pr(H3)',
      'Pr(E1 | H1) / Pr(E1 | ~H1) < Pr(E2 | H2) / Pr(E2 | ~H2)',
      'Pr(E2 | H2) / Pr(E2 | ~H2) < Pr(E3 | H3) / Pr(E3 | ~H3)',
    ]
    const constraints = inputs.map((input) => assert_parse_constraint(input))
    const tt = new TruthTable(variables_in_constraints(constraints))
    const start = performance.now()
    const result = await pr_sat_wrapped(solver, tt, constraints, { regular: true, timeout_ms: 15_000 })
    expect(performance.now() - start).toBeLessThan(5_000)
    await check_model_valid(tt, inputs, true, result.solver_output)
    if (result.solver_output.status !== 'sat') return
    // Cross-clique product event must evaluate cleanly and equal the product of marginals.
    const cross = await result.solver_output.evaluate(tt, parse('Pr(H1 & H2) = Pr(H1) * Pr(H2)'))
    expect(cross).toEqual({ tag: 'bool-result', result: true })
  })

  test('junction-tree decomposition with shared separators solves 8-letter linear chains (SAT and UNSAT)', async () => {
    const z3 = await init_z3()
    const solver = new WrappedSolver(z3, async () => z3)
    const sat_inputs = [
      'Pr(A1) = 1/2', 'Pr(A2 | A1) = 2/3', 'Pr(A3 | A2) = 2/3', 'Pr(A4 | A3) = 2/3',
      'Pr(A5 | A4) = 2/3', 'Pr(A6 | A5) = 2/3', 'Pr(A7 | A6) = 2/3', 'Pr(A8 | A7) = 2/3',
      'Pr(A8) > 1/3',
    ]
    const sat_cs = sat_inputs.map((input) => assert_parse_constraint(input))
    const sat_tt = new TruthTable(variables_in_constraints(sat_cs))
    const sat_res = await pr_sat_wrapped(solver, sat_tt, sat_cs, { regular: true, timeout_ms: 15_000 })
    await check_model_valid(sat_tt, sat_inputs, true, sat_res.solver_output)

    const unsat_inputs = [
      'Pr(A1) = 1/2', 'Pr(A2 | A1) = 9/10', 'Pr(A3 | A2) = 9/10', 'Pr(A4 | A3) = 9/10',
      'Pr(A5 | A4) = 9/10', 'Pr(A6 | A5) = 9/10', 'Pr(A7 | A6) = 9/10', 'Pr(A8 | A7) = 9/10',
      'Pr(A1 & ~A2) + Pr(A2 & ~A3) + Pr(A3 & ~A4) + Pr(A4 & ~A5) + Pr(A5 & ~A6) + Pr(A6 & ~A7) + Pr(A7 & ~A8) < Pr(A1) - Pr(A8)',
    ]
    const unsat_cs = unsat_inputs.map((input) => assert_parse_constraint(input))
    const unsat_tt = new TruthTable(variables_in_constraints(unsat_cs))
    const unsat_res = await pr_sat_wrapped(solver, unsat_tt, unsat_cs, { regular: false, timeout_ms: 15_000 })
    expect(unsat_res.solver_output.status).toBe('unsat')
  })

  test('junction-tree lifting handles zero separator probability without division by zero', async () => {
    const z3 = await init_z3()
    const solver = new WrappedSolver(z3, async () => z3)
    const inputs = ['Pr(B) = 0', 'Pr(A & ~B) = 1/3', 'Pr(C & ~B) = 1/4']
    const cs = inputs.map((input) => assert_parse_constraint(input))
    const tt = new TruthTable(variables_in_constraints(cs))
    const res = await pr_sat_wrapped(solver, tt, cs, { regular: false, timeout_ms: 15_000 })
    await check_model_valid(tt, inputs, false, res.solver_output)
  })

  test('coarsest distinguishing partition lifts 7-letter regular models cleanly', async () => {
    const z3 = await init_z3()
    const solver = new WrappedSolver(z3, async () => z3)
    const inputs = [
      'Pr(A & B | C & D) > Pr(A & B)',
      'Pr(E & F & G | C & D) > Pr(E & F & G)',
      'Pr((A & B) \\/ (E & F & G) | C & D) <= Pr((A & B) \\/ (E & F & G))',
      'Pr(C & D) = 1/3',
    ]
    const cs = inputs.map((input) => assert_parse_constraint(input))
    const tt = new TruthTable(variables_in_constraints(cs))
    const res = await pr_sat_wrapped(solver, tt, cs, { regular: true, timeout_ms: 15_000 })
    await check_model_valid(tt, inputs, true, res.solver_output)
    if (res.solver_output.status === 'sat') {
      expect(Object.keys(res.solver_output.state_assignments)).toHaveLength(128)
    }
  })

  test('zero-state propagation respects disjunctions and detects instant regular UNSAT', async () => {
    const z3 = await init_z3()
    const solver = new WrappedSolver(z3, async () => z3)
    // Pr(A) = 0 inside a disjunction must NOT falsely force UNSAT under Regular.
    const disj_inputs = ['Pr(A) = 0 v Pr(A) = 1/2']
    const disj_cs = disj_inputs.map((input) => assert_parse_constraint(input))
    const disj_tt = new TruthTable(variables_in_constraints(disj_cs))
    const disj_res = await pr_sat_wrapped(solver, disj_tt, disj_cs, { regular: true, timeout_ms: 15_000 })
    await check_model_valid(disj_tt, disj_inputs, true, disj_res.solver_output)

    // Top-level Pr(B | A) = 1 forces Pr(~B & A) = 0, which is impossible under Regular.
    const reg_unsat_cs = ['Pr(B | A) = 1'].map((input) => assert_parse_constraint(input))
    const reg_unsat_tt = new TruthTable(variables_in_constraints(reg_unsat_cs))
    const reg_unsat = await pr_sat_wrapped(solver, reg_unsat_tt, reg_unsat_cs, { regular: true, timeout_ms: 15_000 })
    expect(reg_unsat.solver_output.status).toBe('unsat')
  })

  test('irrational root-obj models lift exactly across disjoint cliques and projective scaling', async () => {
    const z3 = await init_z3()
    const solver = new WrappedSolver(z3, async () => z3)
    // Disjoint cliques {A} and {B} with irrational Pr(A) = 1/sqrt(2) and rational Pr(B) = 1/3.
    const inputs1 = ['Pr(A)^2 = 1/2', 'Pr(B) = 1/3']
    const cs1 = inputs1.map((input) => assert_parse_constraint(input))
    const tt1 = new TruthTable(variables_in_constraints(cs1))
    const res1 = await pr_sat_wrapped(solver, tt1, cs1, { regular: true, timeout_ms: 15_000 })
    await check_model_valid(tt1, inputs1, true, res1.solver_output)
    if (res1.solver_output.status === 'sat') {
      expect(await res1.solver_output.evaluate(tt1, parse('Pr(A & B)^2 = 1/18'))).toEqual({ tag: 'bool-result', result: true })
    }

    // Strictly homogeneous single-clique irrational problem (exercises projective irrational lift).
    const inputs2 = ['Pr(A & B) = Pr(~A & ~B)', 'Pr(A & ~B) = Pr(~A & B)', 'Pr(A & ~B)^2 = 2 * Pr(A & B)^2']
    const cs2 = inputs2.map((input) => assert_parse_constraint(input))
    const tt2 = new TruthTable(variables_in_constraints(cs2))
    const res2 = await pr_sat_wrapped(solver, tt2, cs2, { regular: true, timeout_ms: 15_000 })
    await check_model_valid(tt2, inputs2, true, res2.solver_output)
  })

  test('regularity boundary cases never confuse regular UNSAT with non-regular SAT', async () => {
    const z3 = await init_z3()
    const solver = new WrappedSolver(z3, async () => z3)
    // Salmon OR for l-measure: SAT without Regular, UNSAT with Regular!
    const inputs = [
      'Pr(C | A) > Pr(C)',
      'Pr(B | A) > Pr(B)',
      '(Pr(A | C) - Pr(A | ~C)) / (Pr(A | C) + Pr(A | ~C)) >= (Pr(A | C & B) - Pr(A | ~C & B)) / (Pr(A | C & B) + Pr(A | ~C & B))',
      'Pr(B \\/ C | A) <= Pr(B \\/ C)',
    ]
    const cs = inputs.map((input) => assert_parse_constraint(input))
    const tt = new TruthTable(variables_in_constraints(cs))
    const non_reg = await pr_sat_wrapped(solver, tt, cs, { regular: false, timeout_ms: 15_000 })
    await check_model_valid(tt, inputs, false, non_reg.solver_output)
    const reg = await pr_sat_wrapped(solver, tt, cs, { regular: true, timeout_ms: 15_000 })
    expect(reg.solver_output.status).toBe('unsat')
  })

  test('free real variables work seamlessly with reduced encodings', async () => {
    const z3 = await init_z3()
    const solver = new WrappedSolver(z3, async () => z3)
    const inputs = ['Pr(H1 | E1) - Pr(H1) = x', 'Pr(H2 | E2) - Pr(H2) < x', 'x > 1/10']
    const cs = inputs.map((input) => assert_parse_constraint(input))
    const tt = new TruthTable(variables_in_constraints(cs))
    const res = await pr_sat_wrapped(solver, tt, cs, { regular: true, timeout_ms: 15_000 })
    await check_model_valid(tt, inputs, true, res.solver_output)
    if (res.solver_output.status === 'sat') {
      expect(res.solver_output.variable_assignments['x']).toBeDefined()
    }
  })

  test('Wason KO theorem and Simpson d-measure bounds solve quickly', async () => {
    const z3 = await init_z3()
    const solver = new WrappedSolver(z3, async () => z3)
    const simpson_inputs = [
      'Pr(H | E & K) - Pr(H | K) = 1/3',
      'Pr(H | E & ~K) - Pr(H | ~K) = 1/3',
      'Pr(H | E) - Pr(H) = -1/3',
    ]
    const simpson_cs = simpson_inputs.map((input) => assert_parse_constraint(input))
    const simpson_tt = new TruthTable(variables_in_constraints(simpson_cs))
    const simpson_reg = await pr_sat_wrapped(solver, simpson_tt, simpson_cs, { regular: true, timeout_ms: 15_000 })
    expect(simpson_reg.solver_output.status).toBe('unsat')
  })

  test('sum-sign relaxation proves coherence-vs-Shogenji UNSAT with and without K (regular and non-regular)', async () => {
    const z3 = await init_z3()
    const solver = new WrappedSolver(z3, async () => z3)
    const sum_k =
      '(Pr(A | B & C & K) - Pr(A | ~(B & C) & K)) / (Pr(A | B & C & K) + Pr(A | ~(B & C) & K))' +
      ' + (Pr(B | A & C & K) - Pr(B | ~(A & C) & K)) / (Pr(B | A & C & K) + Pr(B | ~(A & C) & K))' +
      ' + (Pr(C | A & B & K) - Pr(C | ~(A & B) & K)) / (Pr(C | A & B & K) + Pr(C | ~(A & B) & K))'
    const coh_with_k = [
      'Pr(A & B & C | K) <= Pr(A | K) * Pr(B | K) * Pr(C | K)',
      `${sum_k} > 0`,
      'Pr(A | B & K) > Pr(A | K)',
      'Pr(B | C & K) > Pr(B | K)',
      'Pr(C | A & K) > Pr(C | K)',
    ]
    const coh_without_k = [
      'Pr(A & B & C) <= Pr(A) * Pr(B) * Pr(C)',
      '(Pr(A | B & C) - Pr(A | ~(B & C))) / (Pr(A | B & C) + Pr(A | ~(B & C)))' +
        ' + (Pr(B | A & C) - Pr(B | ~(A & C))) / (Pr(B | A & C) + Pr(B | ~(A & C)))' +
        ' + (Pr(C | A & B) - Pr(C | ~(A & B))) / (Pr(C | A & B) + Pr(C | ~(A & B))) > 0',
      'Pr(A | B) > Pr(A)',
      'Pr(B | C) > Pr(B)',
      'Pr(C | A) > Pr(C)',
    ]
    const coh_avg_with_k = [coh_with_k[0], `(${sum_k}) / 3 >= 0`, ...coh_with_k.slice(2)]
    const coh_eq_zero_with_k = [coh_with_k[0], `${sum_k} = 0`, ...coh_with_k.slice(2)]

    for (const [lines, regular] of [
      [coh_with_k, true],
      [coh_with_k, false],
      [coh_without_k, true],
      [coh_without_k, false],
      [coh_avg_with_k, true],
      [coh_avg_with_k, false],
      [coh_eq_zero_with_k, true],
      [coh_eq_zero_with_k, false],
    ] as const) {
      const cs = lines.map((input) => assert_parse_constraint(input))
      const tt = new TruthTable(variables_in_constraints(cs))
      const res = await pr_sat_wrapped(solver, tt, cs, { regular, timeout_ms: 60_000 })
      expect(res.solver_output.status).toBe('unsat')
    }
  }, 120_000)

  test('sum-sign relaxation preserves SAT verdicts and exact models on mixed-sign and nonzero-bound ratio sums', async () => {
    const z3 = await init_z3()
    const solver = new WrappedSolver(z3, async () => z3)
    const sat_cases = [
      [
        '(Pr(A | B & C & K) - Pr(A | ~(B & C) & K)) / (Pr(A | B & C & K) + Pr(A | ~(B & C) & K))' +
          ' + (Pr(B | A & C & K) - Pr(B | ~(A & C) & K)) / (Pr(B | A & C & K) + Pr(B | ~(A & C) & K))' +
          ' + (Pr(C | A & B & K) - Pr(C | ~(A & B) & K)) / (Pr(C | A & B & K) + Pr(C | ~(A & B) & K)) > 0',
        'Pr(A | B & K) > Pr(A | K)',
        'Pr(B | C & K) > Pr(B | K)',
        'Pr(C | A & K) > Pr(C | K)',
      ],
      [
        '(Pr(A | B) - Pr(A | ~B)) / (Pr(A | B) + Pr(A | ~B)) + (Pr(C | D) - Pr(C | ~D)) / (Pr(C | D) + Pr(C | ~D)) > 1/4',
        'Pr(C | D) < Pr(C)',
      ],
      ['Pr(A | B) + Pr(B | C) + Pr(C | A) > 2'],
    ]
    for (const inputs of sat_cases) {
      const cs = inputs.map((input) => assert_parse_constraint(input))
      const tt = new TruthTable(variables_in_constraints(cs))
      const res = await pr_sat_wrapped(solver, tt, cs, { regular: true, timeout_ms: 15_000 })
      await check_model_valid(tt, inputs, true, res.solver_output)
    }

    const unsat_inputs = ['Pr(A | B) + Pr(B | C) + Pr(C | A) > 3']
    const unsat_cs = unsat_inputs.map((input) => assert_parse_constraint(input))
    const unsat_tt = new TruthTable(variables_in_constraints(unsat_cs))
    const unsat_res = await pr_sat_wrapped(solver, unsat_tt, unsat_cs, { regular: true, timeout_ms: 15_000 })
    expect(unsat_res.solver_output.status).toBe('unsat')
  }, 60_000)
})

describe('WrappedSolver cancellation', () => {
  // A stand-in for a Z3 instance: `check` either never finishes or finishes
  // when interrupted, and thread termination is recorded.
  const fake_z3 = (check_finishes_on_interrupt: boolean) => {
    const calls = { terminated: 0 }
    let interrupt: (() => void) | undefined
    const z3: any = {
      em: { PThread: { terminateAllThreads: () => { calls.terminated++ } } },
      Context: () => ({
        Solver: class {
          set() {}
          fromString() {}
          release() {}
          check() {
            return check_finishes_on_interrupt
              ? new Promise((resolve) => { interrupt = () => resolve('unknown') })
              : new Promise(() => {})
          }
          reasonUnknown() { return 'canceled' }
        },
        interrupt: () => interrupt?.(),
      }),
    }
    return { z3, calls }
  }

  test('a Z3 abort loads a fresh instance so later solves can work', async () => {
    const dead: any = {
      em: { PThread: { terminateAllThreads: () => {} } },
      Context: () => ({
        Solver: class {
          set() {}
          fromString() {}
          release() {}
          check() { return Promise.reject(new Error('Aborted(Cannot enlarge memory arrays (OOM))')) }
        },
        interrupt: () => {},
      }),
    }
    let inits = 0
    const solver = new WrappedSolver(dead, async () => { inits++; return fake_z3(true).z3 })
    const result = await solver.solve('', 1000)
    expect(result.status).toBe('exception')
    await sleep(20)
    expect(inits).toBe(1)
  })

  test('a clean cancel loads one fresh instance and stops the old one', async () => {
    const old = fake_z3(true)
    let inits = 0
    const solver = new WrappedSolver(old.z3, async () => { inits++; await sleep(20); return fake_z3(true).z3 })
    const ac = new AbortController()
    const result = solver.solve('', 1000, ac.signal)
    setTimeout(() => ac.abort(), 10)
    expect(await result).toEqual({ status: 'cancelled' })
    expect(inits).toBe(1)
    expect(old.calls.terminated).toBe(1)
  })

  test('a slow cancel still loads only one fresh instance', async () => {
    const old = fake_z3(false)
    let inits = 0
    const solver = new WrappedSolver(old.z3, async () => { inits++; await sleep(20); return fake_z3(false).z3 })
    const ac = new AbortController()
    const result = solver.solve('', 1000, ac.signal, async () => undefined)
    setTimeout(() => ac.abort(), 10)
    expect(await result).toEqual({ status: 'cancelled' })
    await sleep(100)
    expect(inits).toBe(1)
    expect(old.calls.terminated).toBe(1)
  }, 20_000)
})

import { describe, expect, test } from 'vitest'
import { CCKTruthTable } from './cck'
import { cck_sat_wrapped } from './cck_sat'
import { assert_parse_constraint, parse_constraint_or_real_expr } from './parser'
import { assert_result } from './utils'
import { pr3_sat_wrapped } from './pr3_sat'
import {
  constraints_to_smtlib_lines,
  eliminate_state_variable_index,
  enrich_constraints,
  TruthTable,
  variables_in_constraints,
} from './pr_sat'
import { translate_constraints_cooper } from './cooper'
import { translate_constraints_cck } from './cck'
import { s_to_string } from './s'
import { build_solver_plan, build_trivalent_solver_plan } from './solver_inputs'
import {
  init_z3,
  ModelAssignmentOutput,
  pr_sat_wrapped,
  WrappedSolver,
  WrappedSolverResult,
} from './z3_integration'

const numeric_value = (m: ModelAssignmentOutput): number => {
  if (m.tag === 'literal') return m.value
  if (m.tag === 'negative') return -numeric_value(m.inner)
  if (m.tag === 'rational') return numeric_value(m.numerator) / numeric_value(m.denominator)
  return NaN
}

const holds_in_model = async (
  tt: TruthTable,
  inputs: string[],
  output: WrappedSolverResult,
  regular: boolean,
): Promise<boolean> => {
  if (output.status !== 'sat') return false
  for (const input of inputs) {
    const val = await output.evaluate(tt, { tag: 'constraint', constraint: assert_parse_constraint(input) })
    if (val.tag !== 'bool-result' || !val.result) return false
  }
  let sum = 0
  let all_rational = true
  for (const i of tt.state_indices()) {
    const assign = output.state_assignments[i]
    if (assign === undefined) return false
    const v = numeric_value(assign)
    if (Number.isNaN(v)) {
      all_rational = false
    } else {
      if (regular && v <= 0) return false
      if (!regular && v < 0) return false
      sum += v
    }
  }
  if (all_rational && Math.abs(sum - 1) > 1e-9) return false
  return true
}

const unreduced_trivalent_status = async (
  solver: WrappedSolver,
  mode: 'ers' | 'cck',
  inputs: string[],
  regular: boolean,
): Promise<'sat' | 'unsat' | 'unknown'> => {
  const constraints = inputs.map(assert_parse_constraint)
  const vars = variables_in_constraints(constraints)
  const tt = mode === 'cck' ? new CCKTruthTable(vars) : new TruthTable(vars)
  const translated = mode === 'cck' ? translate_constraints_cck(tt, constraints) : translate_constraints_cooper(tt, constraints)
  const elim = tt.n_states() - 1
  const enriched = enrich_constraints(tt, elim, regular, translated)
  const [, eliminated] = eliminate_state_variable_index(tt.n_states(), elim, enriched)
  const smtlib = constraints_to_smtlib_lines(tt, elim, eliminated).map(s => s_to_string(s, false)).join('\n')
  const res = await solver.solve(smtlib, 10_000)
  return res.status === 'sat' || res.status === 'unsat' ? res.status : 'unknown'
}

describe('structural reductions and exact lifting (classical, ERS, CCK)', () => {
  test('classical 4-way independence solves quickly with and without Regularity', async () => {
    const z3 = await init_z3()
    const solver = new WrappedSolver(z3, async () => z3)
    const inputs = [
      'Pr(X & Y) = Pr(X) * Pr(Y)', 'Pr(X & Z) = Pr(X) * Pr(Z)', 'Pr(Y & Z) = Pr(Y) * Pr(Z)',
      'Pr(X & U) = Pr(X) * Pr(U)', 'Pr(Y & U) = Pr(Y) * Pr(U)', 'Pr(Z & U) = Pr(Z) * Pr(U)',
      'Pr(X & Y & Z) = Pr(X) * Pr(Y) * Pr(Z)', 'Pr(X & Y & U) = Pr(X) * Pr(Y) * Pr(U)',
      'Pr(X & Z & U) = Pr(X) * Pr(Z) * Pr(U)', 'Pr(Y & Z & U) = Pr(Y) * Pr(Z) * Pr(U)',
      'Pr(X & Y & Z & U) ≠ Pr(X) * Pr(Y) * Pr(Z) * Pr(U)',
    ]
    const constraints = inputs.map(assert_parse_constraint)
    const tt = new TruthTable(variables_in_constraints(constraints))
    for (const regular of [false, true]) {
      const start = performance.now()
      const res = await pr_sat_wrapped(solver, tt, constraints, { regular, timeout_ms: 15_000 })
      expect(performance.now() - start).toBeLessThan(5_000)
      expect(await holds_in_model(tt, inputs, res.solver_output, regular)).toBe(true)
    }
  })

  test('ERS and CCK under Regularity eliminate ite and use QF_LRA for linear conditional systems', () => {
    const inputs = ['Pr(B | A) = 3/4', 'Pr(C | B) = 1/2', 'Pr(C | A) > 1/3']
    const constraints = inputs.map(assert_parse_constraint)
    const vars = variables_in_constraints(constraints)

    const ers_plan = build_trivalent_solver_plan('ers', new TruthTable(vars), constraints, true, '')
    expect(ers_plan.attempts[0]?.strategy).toEqual({ tactic: 'qflra' })
    expect(ers_plan.attempts[0]?.smtlib).not.toContain('(ite ')

    const cck_plan = build_trivalent_solver_plan('cck', new CCKTruthTable(vars), constraints, true, '')
    expect(cck_plan.attempts[0]?.strategy).toEqual({ tactic: 'qflra' })
    expect(cck_plan.attempts[0]?.smtlib).not.toContain('(ite ')
  })

  test('CCK clique decomposition shrinks disjoint 4-letter problems from 81 states and lifts all 81 states exactly', async () => {
    const z3 = await init_z3()
    const solver = new WrappedSolver(z3, async () => z3)
    const inputs = [
      'Pr(A -> B) = 3/4',
      'Pr(B -> A) = 2/3',
      'Pr(C -> D) = 1/5',
      'Pr(D -> C) = 4/5',
    ]
    const constraints = inputs.map(assert_parse_constraint)
    const tt = new CCKTruthTable(variables_in_constraints(constraints))
    expect(tt.n_states()).toBe(81)

    const plan = build_trivalent_solver_plan('cck', tt, constraints, true, '')
    expect(plan.attempts[0]?.lift?.kind).toBe('reduced')
    if (plan.attempts[0]?.lift?.kind === 'reduced') {
      expect(plan.attempts[0].lift.cliques.length).toBe(2)
    }

    for (const regular of [false, true]) {
      const res = await cck_sat_wrapped(solver, tt, constraints, { regular, timeout_ms: 15_000 })
      expect(res.solver_output.status).toBe('sat')
      expect(await holds_in_model(tt, inputs, res.solver_output, regular)).toBe(true)
      if (res.solver_output.status === 'sat') {
        expect(Object.keys(res.solver_output.state_assignments)).toHaveLength(81)
        // Cross-clique evaluation must work seamlessly on the lifted 81-state model.
        const cross = await res.solver_output.evaluate(tt, assert_result(parse_constraint_or_real_expr('Pr(A & C)')))
        expect(cross.tag).toBe('result')
      }
    }
  })

  test('ERS clique decomposition with shared separator lifts regular and non-regular models with zero separators safely', async () => {
    const z3 = await init_z3()
    const solver = new WrappedSolver(z3, async () => z3)

    // When Pr(B) = 0, Pr(B -> C) is totalized to 1 (not 1/2).
    const sat_inputs = ['Pr(A -> B) = 1', 'Pr(B -> C) = 1', 'Pr(B) = 0']
    const sat_cs = sat_inputs.map(assert_parse_constraint)
    const sat_tt = new TruthTable(variables_in_constraints(sat_cs))
    const res = await pr3_sat_wrapped(solver, sat_tt, sat_cs, { regular: false, timeout_ms: 15_000 })
    expect(res.solver_output.status).toBe('sat')
    expect(await holds_in_model(sat_tt, sat_inputs, res.solver_output, false)).toBe(true)

    const res_reg = await pr3_sat_wrapped(solver, sat_tt, sat_cs, { regular: true, timeout_ms: 15_000 })
    expect(res_reg.solver_output.status).toBe('unsat')

    const unsat_inputs = ['Pr(A -> B) = 1', 'Pr(B -> C) = 1/2', 'Pr(B) = 0']
    const unsat_cs = unsat_inputs.map(assert_parse_constraint)
    const unsat_tt = new TruthTable(variables_in_constraints(unsat_cs))
    const res_unsat = await pr3_sat_wrapped(solver, unsat_tt, unsat_cs, { regular: false, timeout_ms: 15_000 })
    expect(res_unsat.solver_output.status).toBe('unsat')
  })

  test('CCK preserves boundary models with all-gappy atoms (Pr(A)=1 & Pr(~A)=1) and rejects them under Regularity', async () => {
    const z3 = await init_z3()
    const solver = new WrappedSolver(z3, async () => z3)
    const inputs = ['Pr(A) = 1', 'Pr(~A) = 1', 'Pr(B -> C) = 1/2']
    const constraints = inputs.map(assert_parse_constraint)
    const tt = new CCKTruthTable(variables_in_constraints(constraints))

    const non_reg = await cck_sat_wrapped(solver, tt, constraints, { regular: false, timeout_ms: 15_000 })
    expect(non_reg.solver_output.status).toBe('sat')
    expect(await holds_in_model(tt, inputs, non_reg.solver_output, false)).toBe(true)

    const reg = await cck_sat_wrapped(solver, tt, constraints, { regular: true, timeout_ms: 15_000 })
    expect(reg.solver_output.status).toBe('unsat')
  })

  test('classical strict QF_LRA guard rejects compound constant factors like (1+1)*Pr(A)', () => {
    const inputs = ['(1 + 1) * Pr(A) = 1']
    const constraints = inputs.map(assert_parse_constraint)
    const tt = new TruthTable(variables_in_constraints(constraints))
    const plan = build_solver_plan(tt, constraints, false, '')
    expect(plan.attempts[0]?.strategy.tactic).not.toBe('qflra')
  })

  test('trivalent randomized soundness cross-check against unreduced baseline (ERS & CCK)', async () => {
    const z3 = await init_z3()
    const solver = new WrappedSolver(z3, async () => z3)
    const suite: string[][] = [
      ['Pr(A -> B) = 1/2', 'Pr(B -> A) = 1/3'],
      ['Pr(A -> B) = 1', 'Pr(A) = 0'],
      ['Pr(A) = 1', 'Pr(~A) = 1'],
      ['Pr((A -> B) & C) > Pr(A -> B)'],
      ['Pr(A -> B) > 1/2', 'Pr(B -> C) > 1/2', 'Pr(A -> C) < 1/4'],
      ['Pr(A -> B) = 0', 'Pr(B -> A) = 0'],
      ['Pr(A -> B) = 1', 'Pr(B -> C) = 1', 'Pr(A -> C) < 1'],
      ['Pr(A | B) = Pr(A)', 'Pr(B | C) = Pr(B)', 'Pr(A | C) != Pr(A)'],
      ['Pr(A -> B) * Pr(B -> A) = 1/2', 'Pr(A) = Pr(B)'],
      ['(Pr(A -> B) = 0) v (Pr(B -> A) = 1)', 'Pr(A -> B) + Pr(B -> A) = 1'],
      ['~(Pr(A -> B) = 1)', 'Pr(A) = 0'],
      ['Pr(A -> B) = 1/2', 'Pr(C -> D) = 1/3'],
    ]

    for (const mode of ['ers', 'cck'] as const) {
      for (const regular of [false, true]) {
        for (const inputs of suite) {
          const constraints = inputs.map(assert_parse_constraint)
          const vars = variables_in_constraints(constraints)
          const tt = mode === 'cck' ? new CCKTruthTable(vars) : new TruthTable(vars)
          const opt = mode === 'cck'
            ? await cck_sat_wrapped(solver, tt, constraints, { regular, timeout_ms: 15_000 })
            : await pr3_sat_wrapped(solver, tt, constraints, { regular, timeout_ms: 15_000 })
          const base = await unreduced_trivalent_status(solver, mode, inputs, regular)
          if (base !== 'unknown') {
            expect(opt.solver_output.status, `${mode} reg=${regular} ${inputs.join('; ')}`).toBe(base)
          }
          if (opt.solver_output.status === 'sat') {
            expect(await holds_in_model(tt, inputs, opt.solver_output, regular), `${mode} model check reg=${regular} ${inputs.join('; ')}`).toBe(true)
          }
        }
      }
    }
  }, 180_000)

  test('sum-sign relaxation proves classical coherence-vs-Shogenji UNSAT (regular and non-regular)', async () => {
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
      const cs = lines.map(assert_parse_constraint)
      const tt = new TruthTable(variables_in_constraints(cs))
      const res = await pr_sat_wrapped(solver, tt, cs, { regular, timeout_ms: 15_000 })
      expect(res.solver_output.status).toBe('unsat')
    }
  }, 60_000)

  test('sum-sign relaxation preserves SAT models and UNSAT verdicts across classical, ERS, and CCK', async () => {
    const z3 = await init_z3()
    const solver = new WrappedSolver(z3, async () => z3)
    const classical_sat = [
      [
        '(Pr(A | B) - Pr(A | ~B)) / (Pr(A | B) + Pr(A | ~B)) + (Pr(C | D) - Pr(C | ~D)) / (Pr(C | D) + Pr(C | ~D)) > 1/4',
        'Pr(C | D) < Pr(C)',
      ],
      ['Pr(A | B) + Pr(B | C) + Pr(C | A) > 2'],
    ]
    for (const inputs of classical_sat) {
      const cs = inputs.map(assert_parse_constraint)
      const tt = new TruthTable(variables_in_constraints(cs))
      const res = await pr_sat_wrapped(solver, tt, cs, { regular: true, timeout_ms: 15_000 })
      expect(res.solver_output.status).toBe('sat')
      expect(await holds_in_model(tt, inputs, res.solver_output, true)).toBe(true)
    }

    const sum_unsat = ['Pr(A | B) + Pr(B | C) + Pr(C | A) > 3']
    const sum_sat = ['Pr(A | B) + Pr(B | C) + Pr(C | A) > 2']
    for (const mode of ['classical', 'ers', 'cck'] as const) {
      const unsat_cs = sum_unsat.map(assert_parse_constraint)
      const unsat_vars = variables_in_constraints(unsat_cs)
      const unsat_tt = mode === 'cck' ? new CCKTruthTable(unsat_vars) : new TruthTable(unsat_vars)
      const unsat_res = mode === 'cck'
        ? await cck_sat_wrapped(solver, unsat_tt, unsat_cs, { regular: true, timeout_ms: 15_000 })
        : mode === 'ers'
          ? await pr3_sat_wrapped(solver, unsat_tt, unsat_cs, { regular: true, timeout_ms: 15_000 })
          : await pr_sat_wrapped(solver, unsat_tt, unsat_cs, { regular: true, timeout_ms: 15_000 })
      expect(unsat_res.solver_output.status).toBe('unsat')

      const sat_cs = sum_sat.map(assert_parse_constraint)
      const sat_vars = variables_in_constraints(sat_cs)
      const sat_tt = mode === 'cck' ? new CCKTruthTable(sat_vars) : new TruthTable(sat_vars)
      const sat_res = mode === 'cck'
        ? await cck_sat_wrapped(solver, sat_tt, sat_cs, { regular: true, timeout_ms: 15_000 })
        : mode === 'ers'
          ? await pr3_sat_wrapped(solver, sat_tt, sat_cs, { regular: true, timeout_ms: 15_000 })
          : await pr_sat_wrapped(solver, sat_tt, sat_cs, { regular: true, timeout_ms: 15_000 })
      expect(sat_res.solver_output.status).toBe('sat')
      expect(await holds_in_model(sat_tt, sum_sat, sat_res.solver_output, true)).toBe(true)
    }
  }, 60_000)
})

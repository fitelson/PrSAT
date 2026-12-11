import { describe, expect, test } from 'vitest'
import { LETKTruthTable, translate_constraints_letk } from './letk'
import { letk_sat_wrapped } from './letk_sat'
import { assert_parse_constraint, parse_constraint_or_real_expr } from './parser'
import {
  constraints_to_smtlib_lines,
  eliminate_state_variable_index,
  enrich_constraints,
  variables_in_constraints,
} from './pr_sat'
import { s_to_string } from './s'
import { build_letk_solver_plan } from './solver_inputs'
import { assert_result } from './utils'
import {
  init_z3,
  ModelAssignmentOutput,
  WrappedSolver,
  WrappedSolverResult,
} from './z3_integration'

const numeric_value = (m: ModelAssignmentOutput): number => {
  if (m.tag === 'literal') return m.value
  if (m.tag === 'negative') return -numeric_value(m.inner)
  if (m.tag === 'rational') return numeric_value(m.numerator) / numeric_value(m.denominator)
  return NaN
}

const holds_in_letk_model = async (
  tt: LETKTruthTable,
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

const unreduced_letk_status = async (
  solver: WrappedSolver,
  inputs: string[],
  regular: boolean,
): Promise<'sat' | 'unsat' | 'unknown'> => {
  const constraints = inputs.map(assert_parse_constraint)
  const tt = new LETKTruthTable(variables_in_constraints(constraints))
  const translated = translate_constraints_letk(tt, constraints)
  const elim = tt.n_states() - 1
  const enriched = enrich_constraints(tt, elim, regular, translated)
  const [, eliminated] = eliminate_state_variable_index(tt.n_states(), elim, enriched)
  const smtlib = constraints_to_smtlib_lines(tt, elim, eliminated).map(s => s_to_string(s, false)).join('\n')
  const res = await solver.solve(smtlib, 10_000)
  return res.status === 'sat' || res.status === 'unsat' ? res.status : 'unknown'
}

describe('TwistPrSAT (LET_K+) base-6 structural reductions and exact lifting', () => {
  test('4-letter disjoint LET_K+ problem (1296 states) decomposes and lifts all 1296 states cleanly', async () => {
    const z3 = await init_z3()
    const solver = new WrappedSolver(z3, async () => z3)
    const inputs = [
      'Pr(A) = 3/5',
      'Pr(~A) = 1/2',
      'Pr(○A) = 1/5',
      'Pr(B | A) = 2/3',
      'Pr(C) = 1/2',
      'Pr(D | C) = 3/4',
    ]
    const constraints = inputs.map(assert_parse_constraint)
    const tt = new LETKTruthTable(variables_in_constraints(constraints))
    expect(tt.n_states()).toBe(1296)

    const plan = build_letk_solver_plan(tt, constraints, true, '')
    expect(plan.attempts[0]?.strategy).toEqual({ tactic: 'qflra' })
    expect(plan.attempts[0]?.lift?.kind).toBe('reduced')
    if (plan.attempts[0]?.lift?.kind === 'reduced') {
      expect(plan.attempts[0].lift.cliques.length).toBe(2)
    }

    for (const regular of [false, true]) {
      const start = performance.now()
      const res = await letk_sat_wrapped(solver, tt, constraints, { regular, timeout_ms: 15_000 })
      expect(performance.now() - start).toBeLessThan(5_000)
      expect(res.solver_output.status).toBe('sat')
      expect(await holds_in_letk_model(tt, inputs, res.solver_output, regular)).toBe(true)
      if (res.solver_output.status === 'sat') {
        expect(Object.keys(res.solver_output.state_assignments)).toHaveLength(1296)
        const cross = await res.solver_output.evaluate(tt, assert_result(parse_constraint_or_real_expr('Pr(A & C)')))
        expect(cross.tag).toBe('result')
      }
    }
  })

  test('paraconsistent glut (Pr(A) = 1 & Pr(~A) = 1) is preserved and never falsely zeroed', async () => {
    const z3 = await init_z3()
    const solver = new WrappedSolver(z3, async () => z3)
    const inputs = ['Pr(A) = 1', 'Pr(~A) = 1', 'Pr(○A) = 0']
    const constraints = inputs.map(assert_parse_constraint)
    const tt = new LETKTruthTable(variables_in_constraints(constraints))

    const non_reg = await letk_sat_wrapped(solver, tt, constraints, { regular: false })
    expect(non_reg.solver_output.status).toBe('sat')
    expect(await holds_in_letk_model(tt, inputs, non_reg.solver_output, false)).toBe(true)

    const reg = await letk_sat_wrapped(solver, tt, constraints, { regular: true })
    expect(reg.solver_output.status).toBe('unsat')
  })

  test('irrational LET_K+ models lift and evaluate exactly', async () => {
    const z3 = await init_z3()
    const solver = new WrappedSolver(z3, async () => z3)
    const inputs = ['Pr(A & B) = Pr(A) * Pr(B)', 'Pr(A) = Pr(B)', 'Pr(A & B) = 1/2']
    const constraints = inputs.map(assert_parse_constraint)
    const tt = new LETKTruthTable(variables_in_constraints(constraints))

    for (const regular of [false, true]) {
      const res = await letk_sat_wrapped(solver, tt, constraints, { regular })
      expect(res.solver_output.status).toBe('sat')
      expect(await holds_in_letk_model(tt, inputs, res.solver_output, regular)).toBe(true)
    }
  })

  test('soundness cross-check against unreduced LET_K+ baseline (1- and 2-letter problems)', async () => {
    const z3 = await init_z3()
    const solver = new WrappedSolver(z3, async () => z3)
    const suite: string[][] = [
      ['Pr(A) = 3/5', 'Pr(~A) = 1/2', 'Pr(○A) = 1/5'],
      ['Pr(A) = 1', 'Pr(~A) = 1'],
      ['Pr(A) = 0', 'Pr(~A) = 0'],
      ['Pr(○A) > Pr(A v ~A)'],
      ['Pr(A | B) = 1', 'Pr(B) > 0', 'Pr(~A | B) = 1'],
      ['Pr(A | B) = 0', 'Pr(B | A) = 0'],
      ['Pr(A & B) = Pr(A) * Pr(B)', 'Pr(A) = 1/2', 'Pr(~B) = 1/3', 'Pr(○A) = 1/4'],
      ['Pr(A | B) > Pr(A)', 'Pr(B | A) < Pr(B)'],
      ['Pr(A -> B) = 1/2', 'Pr(○(A v ~B)) = 1/3'],
      ['(Pr(A) = 0) v (Pr(~A) = 0)', 'Pr(○A) = 1/2'],
    ]

    for (const regular of [false, true]) {
      for (const inputs of suite) {
        const constraints = inputs.map(assert_parse_constraint)
        const tt = new LETKTruthTable(variables_in_constraints(constraints))
        const opt = await letk_sat_wrapped(solver, tt, constraints, { regular, timeout_ms: 15_000 })
        const base = await unreduced_letk_status(solver, inputs, regular)
        if (base !== 'unknown') {
          expect(opt.solver_output.status, `letk reg=${regular} ${inputs.join('; ')}`).toBe(base)
        }
        if (opt.solver_output.status === 'sat') {
          expect(await holds_in_letk_model(tt, inputs, opt.solver_output, regular), `letk model reg=${regular} ${inputs.join('; ')}`).toBe(true)
        }
      }
    }
  }, 180_000)

  test('sum-sign relaxation proves UNSAT and preserves exact LET_K+ SAT models on ratio sums', async () => {
    const z3 = await init_z3()
    const solver = new WrappedSolver(z3, async () => z3)

    const unsat_cases = [
      ['Pr(A | B) + Pr(B | C) + Pr(C | A) > 3'],
      [
        '(Pr(A | B) - Pr(A | ~B)) / (Pr(A | B) + Pr(A | ~B)) + (Pr(C | D) - Pr(C | ~D)) / (Pr(C | D) + Pr(C | ~D)) > 0',
        'Pr(A | B) <= Pr(A | ~B)',
        'Pr(C | D) <= Pr(C | ~D)',
      ],
    ]
    for (const inputs of unsat_cases) {
      const cs = inputs.map(assert_parse_constraint)
      const tt = new LETKTruthTable(variables_in_constraints(cs))
      const res = await letk_sat_wrapped(solver, tt, cs, { regular: true, timeout_ms: 15_000 })
      expect(res.solver_output.status).toBe('unsat')
    }

    const sat_cases = [
      ['Pr(A | B) + Pr(B | C) + Pr(C | A) > 2'],
      [
        '(Pr(A | B) - Pr(A | ~B)) / (Pr(A | B) + Pr(A | ~B)) + (Pr(C | D) - Pr(C | ~D)) / (Pr(C | D) + Pr(C | ~D)) > 1/4',
        'Pr(C | D) < Pr(C | ~D)',
      ],
    ]
    for (const inputs of sat_cases) {
      const cs = inputs.map(assert_parse_constraint)
      const tt = new LETKTruthTable(variables_in_constraints(cs))
      const res = await letk_sat_wrapped(solver, tt, cs, { regular: true, timeout_ms: 15_000 })
      expect(res.solver_output.status).toBe('sat')
      expect(await holds_in_letk_model(tt, inputs, res.solver_output, true)).toBe(true)
    }
  }, 60_000)
})

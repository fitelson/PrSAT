import { describe, expect, test } from 'vitest'
import { assert_parse_constraint, parse_constraint_or_real_expr } from './parser'
import { constraints_to_smtlib_lines, eliminate_state_variable_index, enrich_constraints, translate, TruthTable, variables_in_constraints } from './pr_sat'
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

import { describe, expect, test } from 'vitest'
import { assert_parse_constraint, parse_constraint_or_real_expr } from './parser'
import { TruthTable, variables_in_constraints } from './pr_sat'
import { LETKTruthTable } from './letk'
import { letk_sat_wrapped } from './letk_sat'
import { init_z3, model_assignment_output_to_string, pr_sat_wrapped, WrappedSolver } from './z3_integration'
import { ConstraintOrRealExpr } from './types'
import { assert_result, sleep } from './utils'

// These tests exercise `letk_sat_wrapped` and `WrappedSolver`, the solve path
// the browser app uses: LET_K+ translation, one shared Z3 context, and the
// LET_K+ model evaluator.

const solve = async (solver: WrappedSolver, inputs: string[], timeout_ms: number = 20_000) => {
  const constraints = inputs.map((input) => assert_parse_constraint(input))
  const tt = new LETKTruthTable(variables_in_constraints(constraints))
  const result = await letk_sat_wrapped(solver, tt, constraints, { timeout_ms })
  return { tt, output: result.solver_output, smtlib: result.smtlib_input }
}

const parse = (input: string): ConstraintOrRealExpr => assert_result(parse_constraint_or_real_expr(input))

describe('letk_sat_wrapped', () => {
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

  test('large exact probabilities keep every digit in the six-valued table', async () => {
    const z3 = await init_z3()
    const solver = new WrappedSolver(z3, async () => z3)
    // The regions T (state 0) and F (state 4) of A get all the mass.
    const { output } = await solve(solver, [
      'Pr(A & oA) = 12345678901234567891/100000000000000000000',
      'Pr(~A & oA) = 87654321098765432109/100000000000000000000',
    ])
    expect(output.status).toBe('sat')
    if (output.status !== 'sat') return
    expect(model_assignment_output_to_string(output.state_assignments[0])).toEqual('12345678901234567891 / 100000000000000000000')
    expect(model_assignment_output_to_string(output.state_assignments[4])).toEqual('87654321098765432109 / 100000000000000000000')
  })

  test('SMT-LIB builtin names are usable as variable names', async () => {
    const z3 = await init_z3()
    const solver = new WrappedSolver(z3, async () => z3)
    const { output, smtlib } = await solve(solver, ['and = 2 & true = 1 & or > and'])
    expect(output.status).toBe('sat')
    expect(smtlib).toContain('(declare-const v_and Real)')
  })

  test('the connective words o, cnot and v are usable as variable names', async () => {
    const z3 = await init_z3()
    const solver = new WrappedSolver(z3, async () => z3)
    const { tt, output, smtlib } = await solve(solver, ['Pr(oA v cnot oA) = o', 'cnot = 2 v v = 3', 'cnot != 2'])
    expect(output.status).toBe('sat')
    expect(smtlib).toContain('(declare-const v_o Real)')
    expect(smtlib).toContain('(declare-const v_cnot Real)')
    expect(smtlib).toContain('(declare-const v_v Real)')
    if (output.status !== 'sat') return
    // Proposition 4(6): a formula or its classical negation is designated in
    // every state, so the probability is 1.
    expect(output.variable_assignments['o']).toEqual({ tag: 'literal', value: 1 })
    expect(output.variable_assignments['v']).toEqual({ tag: 'literal', value: 3 })
    expect(await output.evaluate(tt, parse('Pr(oA v cnot oA) = o'))).toEqual({ tag: 'bool-result', result: true })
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
    expect(await output.evaluate(tt, parse('(1 = 1) v (Pr(A | B) = 0)'))).toEqual({ tag: 'bool-result', result: true, undefined_terms: true })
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

  test('the solver agrees on a biconditional and its two conditionals when a side can be undefined', async () => {
    const z3 = await init_z3()
    const solver = new WrappedSolver(z3, async () => z3)
    const side = 'Pr(A | B) = 1/2'
    for (const other of ['Pr(B) = 0', 'Pr(B) > 0', 'Pr(A & B) = 1/4']) {
      for (const extra of [[], ['Pr(B) = 0'], ['Pr(B) = 1/2']]) {
        const iff = await solve(solver, [`(${side}) <-> (${other})`, ...extra])
        const both = await solve(solver, [`((${side}) -> (${other})) & ((${other}) -> (${side}))`, ...extra])
        expect(iff.output.status, `${other} with ${extra.join(', ')}`).toBe(both.output.status)
      }
    }
  })

  test('hitting the time limit reports unknown', async () => {
    const z3 = await init_z3()
    const solver = new WrappedSolver(z3, async () => z3)
    const start = performance.now()
    // The Chromium timeout regression uses this problem too.
    const { output } = await solve(solver, [
      'Pr(A)^5 + Pr(~A)^5 + Pr(B)^5 + Pr(~B)^5 = 1/3',
      'Pr(A & B)^3 = Pr(B | A)^2 * Pr(~A)',
      'Pr(A & ~B) * Pr(~A & B) * Pr(oA & oB) = 1/1000',
      'Pr(A | B) > Pr(oA)^2 + 1/5',
      'Pr(B | ~A) = Pr(oB | A)^3 + 1/4',
    ], 1000)
    expect(output.status).toBe('unknown')
    if (output.status === 'unknown') expect(output.reason).toBe('timeout')
    expect(performance.now() - start).toBeGreaterThanOrEqual(900)

    // The shared context must be fully usable after a timeout.
    for (let i = 0; i < 3; i++) {
      expect((await solve(solver, ['Pr(A) = 1/2', 'Pr(B | A) = 1/3'])).output.status).toBe('sat')
      expect((await solve(solver, ['Pr(A & ~A & oA) > 0'])).output.status).toBe('unsat')
    }
  }, 120_000)
})

describe('pr_sat_wrapped (inherited classical path)', () => {
  test('shares the context and reports exact variable values', async () => {
    const z3 = await init_z3()
    let contexts = 0
    const counting = { ...z3, Context: ((name: string) => { contexts++; return z3.Context(name) }) as typeof z3.Context }
    const solver = new WrappedSolver(counting, async () => counting)
    const constraints = ['Pr(A) = x', 'x = 9007199254740993/9007199254740994'].map((input) => assert_parse_constraint(input))
    const tt = new TruthTable(variables_in_constraints(constraints))
    for (let i = 0; i < 3; i++) {
      const { solver_output } = await pr_sat_wrapped(solver, tt, constraints, { timeout_ms: 20_000 })
      expect(solver_output.status).toBe('sat')
      if (solver_output.status !== 'sat') return
      expect(model_assignment_output_to_string(solver_output.variable_assignments['x'])).toEqual('9007199254740993 / 9007199254740994')
    }
    expect(contexts).toBe(1)
  })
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

  test('a cancelled LET_K+ solve also loads one fresh instance and stops the old one', async () => {
    const old = fake_z3(true)
    let inits = 0
    const solver = new WrappedSolver(old.z3, async () => { inits++; await sleep(20); return fake_z3(true).z3 })
    const constraints = [assert_parse_constraint('Pr(A) = 1/2')]
    const tt = new LETKTruthTable(variables_in_constraints(constraints))
    const ac = new AbortController()
    const result = letk_sat_wrapped(solver, tt, constraints, { timeout_ms: 1000, abort_signal: ac.signal })
    setTimeout(() => ac.abort(), 10)
    expect((await result).solver_output).toEqual({ status: 'cancelled' })
    expect(inits).toBe(1)
    expect(old.calls.terminated).toBe(1)
  })
})

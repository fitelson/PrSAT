import { describe, expect, test } from 'vitest'
import { CCKTruthTable } from './cck'
import { cck_sat_wrapped } from './cck_sat'
import { assert_parse_constraint, parse_constraint_or_real_expr } from './parser'
import { pr3_sat_wrapped } from './pr3_sat'
import { TruthTable, variables_in_constraints } from './pr_sat'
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
    const { output } = await solve(solver, [
      'Pr(X & Y) = Pr(X) * Pr(Y)', 'Pr(X & Z) = Pr(X) * Pr(Z)', 'Pr(Y & Z) = Pr(Y) * Pr(Z)',
      'Pr(X & U) = Pr(X) * Pr(U)', 'Pr(Y & U) = Pr(Y) * Pr(U)', 'Pr(Z & U) = Pr(Z) * Pr(U)',
      'Pr(X & Y & Z) = Pr(X) * Pr(Y) * Pr(Z)', 'Pr(X & Y & U) = Pr(X) * Pr(Y) * Pr(U)',
      'Pr(X & Z & U) = Pr(X) * Pr(Z) * Pr(U)', 'Pr(Y & Z & U) = Pr(Y) * Pr(Z) * Pr(U)',
      'Pr(X & Y & Z & U) ≠ Pr(X) * Pr(Y) * Pr(Z) * Pr(U)',
    ], 1000)
    expect(output.status).toBe('unknown')
    expect(performance.now() - start).toBeGreaterThanOrEqual(900)

    // The shared context must be fully usable after a timeout.
    for (let i = 0; i < 3; i++) {
      expect((await solve(solver, ['Pr(A) = 1/2', 'Pr(B | A) = 1/3'])).output.status).toBe('sat')
      expect((await solve(solver, ['Pr(A) > 1'])).output.status).toBe('unsat')
    }
  }, 120_000)
})

// The same solve path serves the two trivalent modes, each with its own
// translation and model evaluator.

type Mode = 'classical' | 'ers' | 'cck'

const solve_in = async (mode: Mode, solver: WrappedSolver, inputs: string[], timeout_ms: number = 20_000) => {
  const constraints = inputs.map((input) => assert_parse_constraint(input))
  const variables = variables_in_constraints(constraints)
  const tt = mode === 'cck' ? new CCKTruthTable(variables) : new TruthTable(variables)
  const result = mode === 'ers' ? await pr3_sat_wrapped(solver, tt, constraints, { timeout_ms })
    : mode === 'cck' ? await cck_sat_wrapped(solver, tt, constraints, { timeout_ms })
    : await pr_sat_wrapped(solver, tt, constraints, { timeout_ms })
  return { tt, output: result.solver_output, smtlib: result.smtlib_input }
}

describe('all semantic modes', () => {
  test('classical, ERS and CCK solves share one Z3 context', async () => {
    const z3 = await init_z3()
    let contexts = 0
    const counting = { ...z3, Context: ((name: string) => { contexts++; return z3.Context(name) }) as typeof z3.Context }
    const solver = new WrappedSolver(counting, async () => counting)
    const modes: Mode[] = ['classical', 'ers', 'cck']
    // More solves than a context per solve could survive (about 186).
    for (let i = 0; i < 240; i++) {
      const { output } = await solve_in(modes[i % modes.length], solver, ['Pr(A) = 1/2'])
      expect(output.status).toBe('sat')
    }
    expect(contexts).toBe(1)
  }, 300_000)
})

describe.each<Mode>(['ers', 'cck'])('trivalent mode %s', (mode) => {
  test('values of real variables are part of the result and exact', async () => {
    const z3 = await init_z3()
    const solver = new WrappedSolver(z3, async () => z3)
    const { output } = await solve_in(mode, solver, ['x = 9007199254740993 & y^2 = 2 & y > 0'])
    expect(output.status).toBe('sat')
    if (output.status !== 'sat') return
    expect(model_assignment_output_to_string(output.variable_assignments['x'])).toEqual('9007199254740993')
    expect(output.variable_assignments['y']).toEqual({ tag: 'generic-root-obj', degree: 2, coefficients: [1, 0, -2], index: 2 })
  })

  test('variables are reported alongside a probability table', async () => {
    const z3 = await init_z3()
    const solver = new WrappedSolver(z3, async () => z3)
    const { output } = await solve_in(mode, solver, ['Pr(A) = x', 'x = 1/3'])
    expect(output.status).toBe('sat')
    if (output.status !== 'sat') return
    expect(model_assignment_output_to_string(output.variable_assignments['x'])).toEqual('1 / 3')
    expect(Object.keys(output.variable_assignments)).toEqual(['x'])
  })

  test('SMT-LIB builtin names are usable as variable names', async () => {
    const z3 = await init_z3()
    const solver = new WrappedSolver(z3, async () => z3)
    const { output, smtlib } = await solve_in(mode, solver, ['and = 2 & true = 1 & or > and'])
    expect(output.status).toBe('sat')
    expect(smtlib).toContain('(declare-const v_and Real)')
  })

  test('a variable Z3 leaves unassigned can still be evaluated', async () => {
    const z3 = await init_z3()
    const solver = new WrappedSolver(z3, async () => z3)
    const { tt, output } = await solve_in(mode, solver, ['Pr(A) = 1/2', '0*x = 0'])
    expect(output.status).toBe('sat')
    if (output.status !== 'sat') return
    expect((await output.evaluate(tt, parse('x'))).tag).toBe('result')
    expect(output.variable_assignments['x']).toBeDefined()
  })

  test('nested powers are capped after the trivalent translation', async () => {
    const z3 = await init_z3()
    const solver = new WrappedSolver(z3, async () => z3)
    await expect(solve_in(mode, solver, ['(Pr(A -> B)^1024)^1024 = 1'])).rejects.toThrow('Nested exponents multiply')
    expect((await solve_in(mode, solver, ['(Pr(A -> B)^4)^4 = 1'])).output.status).toBe('sat')
  })

  test('hitting the time limit reports unknown and leaves the shared context usable', async () => {
    const z3 = await init_z3()
    const solver = new WrappedSolver(z3, async () => z3)
    const { output } = await solve_in(mode, solver, [
      'Pr(X & Y) = Pr(X) * Pr(Y)', 'Pr(X & Z) = Pr(X) * Pr(Z)', 'Pr(Y & Z) = Pr(Y) * Pr(Z)',
      'Pr(X & U) = Pr(X) * Pr(U)', 'Pr(Y & U) = Pr(Y) * Pr(U)', 'Pr(Z & U) = Pr(Z) * Pr(U)',
      'Pr(X & Y & Z) = Pr(X) * Pr(Y) * Pr(Z)', 'Pr(X & Y & U) = Pr(X) * Pr(Y) * Pr(U)',
      'Pr(X & Z & U) = Pr(X) * Pr(Z) * Pr(U)', 'Pr(Y & Z & U) = Pr(Y) * Pr(Z) * Pr(U)',
      'Pr(X & Y & Z & U) ≠ Pr(X) * Pr(Y) * Pr(Z) * Pr(U)',
    ], 1000)
    expect(output.status).toBe('unknown')
    expect((await solve_in(mode, solver, ['Pr(A) = 1/2', 'Pr(B | A) = 1/3'])).output.status).toBe('sat')
    expect((await solve_in(mode, solver, ['Pr(A) > 1'])).output.status).toBe('unsat')
  }, 120_000)
})

describe('trivalent undefined terms', () => {
  // In both models below a probability has zero true-plus-false mass. The
  // trivalent modes give such a probability the value 1, so it is defined;
  // only a division the user wrote can be undefined.
  const cases: { mode: Mode, constraints: string[], zero_mass: string, zero: string }[] = [
    { mode: 'ers', constraints: ['Pr(A -> B) = 1', 'Pr(A) = 0'], zero_mass: 'Pr(A -> B)', zero: 'Pr(A)' },
    { mode: 'cck', constraints: ['Pr(A) = 1', 'Pr(~A) = 1'], zero_mass: 'Pr(A)', zero: '(1 - Pr(A))' },
  ]

  test.each(cases)('$mode: a totalized probability is defined; a zero denominator is flagged', async ({ mode, constraints, zero_mass, zero }) => {
    const z3 = await init_z3()
    const solver = new WrappedSolver(z3, async () => z3)
    const { tt, output } = await solve_in(mode, solver, constraints)
    expect(output.status).toBe('sat')
    if (output.status !== 'sat') return
    expect(await output.evaluate(tt, parse(zero_mass))).toEqual({ tag: 'result', result: { tag: 'literal', value: 1 } })
    expect(await output.evaluate(tt, parse(`${zero_mass} = 1`))).toEqual({ tag: 'bool-result', result: true })
    expect(await output.evaluate(tt, parse(`1 / ${zero} = 0`))).toEqual({ tag: 'bool-result', result: false, undefined_terms: true })
    expect(await output.evaluate(tt, parse(`~(1 / ${zero} = 0)`))).toEqual({ tag: 'bool-result', result: false, undefined_terms: true })
    expect(await output.evaluate(tt, parse(`(1 = 1) v (1 / ${zero} = 0)`))).toEqual({ tag: 'bool-result', result: true, undefined_terms: true })
    expect(await output.evaluate(tt, parse(`1 / ${zero}`))).toEqual({ tag: 'div0' })
  })

  test.each(cases)('$mode: a biconditional agrees with its two conditionals when a side is undefined', async ({ mode, constraints, zero }) => {
    const z3 = await init_z3()
    const solver = new WrappedSolver(z3, async () => z3)
    const { tt, output } = await solve_in(mode, solver, constraints)
    expect(output.status).toBe('sat')
    if (output.status !== 'sat') return
    const undefined_claim = `1 / ${zero} = 0`
    for (const [left, right] of [[undefined_claim, '1 = 2'], [undefined_claim, '1 = 1'], ['1 = 1', undefined_claim], [undefined_claim, `1 / ${zero} = 1`]]) {
      const iff = await output.evaluate(tt, parse(`(${left}) <-> (${right})`))
      const both = await output.evaluate(tt, parse(`((${left}) -> (${right})) & ((${right}) -> (${left}))`))
      expect(iff.tag).toBe('bool-result')
      if (iff.tag !== 'bool-result' || both.tag !== 'bool-result') continue
      expect(iff.result).toBe(both.result)
      expect(iff.undefined_terms).toBe(true)
    }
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
})

import { afterAll, describe, expect, test, vi } from 'vitest'
import { assert_parse_constraint, parse_constraint_or_real_expr } from './parser'
import { constraints_to_smtlib_lines, eliminate_state_variable_index, enrich_constraints, parse_s, translate, TruthTable, variables_in_constraints } from './pr_sat'
import { s_to_string } from './s'
import * as z3_integration from './z3_integration'
import { init_z3, pr_sat_wrapped, WrappedSolver, type ModelAssignmentOutput, type SolverAttempt, type WrappedSolverResult } from './z3_integration'
import { ConstraintOrRealExpr, PrSat } from './types'
import { assert_result, sleep } from './utils'

// Regression tests for the December 2026 review of src/z3_integration.ts:
// the solve must end itself (time limit, Z3 failure, cancel), reading and
// evaluating a model must never block the calling thread or lie, and a model
// from a reduced solver input is checked before it is shown.

// Lets one test put extra solver attempts in front of the real plan.
const injected: { attempt: SolverAttempt | SolverAttempt[] | undefined } = { attempt: undefined }
vi.mock('./solver_inputs', async (original) => {
  const actual = await original<typeof import('./solver_inputs')>()
  return {
    ...actual,
    build_solver_plan: (...args: Parameters<typeof actual.build_solver_plan>) => {
      const plan = actual.build_solver_plan(...args)
      return injected.attempt === undefined ? plan : { ...plan, attempts: [...[injected.attempt].flat(), ...plan.attempts] }
    },
  }
})

type Constraint = PrSat['Constraint']
type Z3 = Awaited<ReturnType<typeof init_z3>>

const instances: Z3[] = []
const real_z3 = async (): Promise<Z3> => {
  const z3 = await init_z3()
  instances.push(z3)
  return z3
}
afterAll(() => {
  for (const z3 of instances) {
    try {
      (z3 as unknown as { em: { PThread: { terminateAllThreads(): void } } }).em.PThread.terminateAllThreads()
    } catch {
      // already stopped
    }
  }
})

const parse = (input: string): ConstraintOrRealExpr => assert_result(parse_constraint_or_real_expr(input))

const problem = (inputs: string[]) => {
  const constraints = inputs.map((input) => assert_parse_constraint(input))
  const tt = new TruthTable(variables_in_constraints(constraints))
  return { constraints, tt }
}

const solve = async (solver: WrappedSolver, inputs: string[], options: { regular?: boolean, timeout_ms?: number } = {}) => {
  const { constraints, tt } = problem(inputs)
  const result = await pr_sat_wrapped(solver, tt, constraints, { regular: options.regular ?? false, timeout_ms: options.timeout_ms ?? 20_000 })
  return { tt, output: result.solver_output }
}

/** The classic solver input: one variable per state, nothing else. */
const classic_input = (tt: TruthTable, constraints: Constraint[], regular: boolean = false): string => {
  const eliminate = tt.n_states() - 1
  const [, eliminated] = eliminate_state_variable_index(tt.n_states(), eliminate, enrich_constraints(tt, eliminate, regular, translate(tt, constraints)))
  return constraints_to_smtlib_lines(tt, eliminate, eliminated).map((line) => s_to_string(line, false)).join('\n')
}

/** Fails, instead of hanging the test run, when `work` does not finish in time. */
const within = async <T>(ms: number, work: Promise<T>): Promise<T> => {
  let timer: ReturnType<typeof setTimeout> | undefined
  const late = new Promise<never>((_, reject) => {
    timer = setTimeout(() => reject(new Error(`still pending after ${ms} ms`)), ms)
  })
  try {
    return await Promise.race([work, late])
  } finally {
    clearTimeout(timer)
  }
}

/** The longest time the calling thread was blocked while `work` ran. */
const longest_block = async <T>(work: () => Promise<T>): Promise<{ value: T, blocked_ms: number }> => {
  let last = performance.now()
  let blocked_ms = 0
  const timer = setInterval(() => {
    const now = performance.now()
    blocked_ms = Math.max(blocked_ms, now - last)
    last = now
  }, 10)
  try {
    const value = await work()
    blocked_ms = Math.max(blocked_ms, performance.now() - last)
    return { value, blocked_ms }
  } finally {
    clearInterval(timer)
  }
}

// No solver input or strategy answers this problem quickly.
const HARD = [
  'Pr(A)^5 + Pr(B)^5 + Pr(C)^5 = 1/3',
  'Pr(A & B)^3 = Pr(C | A)^2 * Pr(B)',
  'Pr(A & C) * Pr(B & C) * Pr(A & B) = 1/1000',
  'Pr(A | B & C) > Pr(A)^2 + 1/5',
  'Pr(D | A) = Pr(D | ~A)^3 + 1/4',
]

// A stand-in for a Z3 instance. `check` answers `answer`, or never returns
// when `answer` is undefined (an interrupt does not reach it either).
// `from_string_error` is what reading a solver input throws, if anything.
// `check`, when given, answers for each solver input instead of `answer`.
type FakeAnswer = 'sat' | 'unsat' | 'unknown'
const fake_z3 = (answer: FakeAnswer | undefined, from_string_error?: string, check?: (input: string) => Promise<FakeAnswer>) => {
  const worker: { onerror?: (event: unknown) => unknown } = {}
  const calls = { terminated: 0, checks: 0, interrupts: 0, released: 0, low_level: 0, timeouts: [] as { input: string, ms: number }[] }
  const z3: any = {
    em: { PThread: { terminateAllThreads: () => { calls.terminated++ }, runningWorkers: [worker], unusedWorkers: [] } },
    // The low-level API, which z3-solver's finalizers call to free objects.
    Z3: { solver_dec_ref: () => { calls.low_level++ } },
    Context: () => ({
      Solver: class {
        timeout_ms = 0
        input = ''
        set(name: string, value: number) {
          if (name === 'timeout') this.timeout_ms = value
        }
        fromString(input: string) {
          if (from_string_error !== undefined) throw new Error(from_string_error)
          this.input = input
        }
        release() { calls.released++ }
        check() {
          calls.checks++
          calls.timeouts.push({ input: this.input, ms: this.timeout_ms })
          if (check !== undefined) return check(this.input)
          return answer === undefined ? new Promise(() => {}) : Promise.resolve(answer)
        }
        reasonUnknown() { return 'unknown' }
        model() { return { decls: () => [] } }
      },
      interrupt: () => { calls.interrupts++ },
    }),
  }
  return { z3, calls, worker }
}

describe('the solve ends itself', () => {
  test('at the time limit it answers unknown/timeout even when Z3 never returns, and replaces that Z3', async () => {
    const stuck = fake_z3(undefined)
    const fresh = fake_z3('unsat')
    let inits = 0
    const solver = new WrappedSolver(stuck.z3, async () => { inits++; return fresh.z3 })
    const start = performance.now()
    const result = await within(3000, solver.solve('', 300))
    const elapsed = performance.now() - start
    expect(result).toEqual({ status: 'unknown', reason: 'timeout' })
    expect(elapsed).toBeGreaterThanOrEqual(290)
    expect(elapsed).toBeLessThan(300 + 600)
    expect(stuck.calls.interrupts).toBeGreaterThanOrEqual(1)
    // A second after the interrupt the stuck instance is given up.
    await sleep(1100)
    expect(inits).toBe(1)
    expect(stuck.calls.terminated).toBe(1)
    expect(await within(3000, solver.solve('', 300))).toEqual({ status: 'unsat' })
  })

  test('a solve started while the next one waits for the replacement runs on the fresh Z3', async () => {
    const stuck = fake_z3(undefined)
    const fresh = fake_z3('unsat')
    const solver = new WrappedSolver(stuck.z3, async () => { await sleep(50); return fresh.z3 })
    expect((await within(3000, solver.solve('', 100))).status).toBe('unknown')
    // The stuck call is still being waited for; this solve must not run on that instance.
    expect(await within(5000, solver.solve('', 2000))).toEqual({ status: 'unsat' })
    expect(fresh.calls.checks).toBe(1)
  })

  test('with the real Z3, a hard problem ends as unknown/timeout within half a second of the limit', async () => {
    const z3 = await real_z3()
    const solver = new WrappedSolver(z3, async () => z3)
    const start = performance.now()
    const { output } = await within(10_000, solve(solver, HARD, { timeout_ms: 1000 }))
    const elapsed = performance.now() - start
    expect(output).toMatchObject({ status: 'unknown', reason: 'timeout' })
    expect(elapsed).toBeGreaterThanOrEqual(900)
    expect(elapsed).toBeLessThan(1000 + LATE_MS)
    // The same instance still answers afterwards.
    expect((await solve(solver, ['Pr(A) = 1/2', 'Pr(B | A) = 1/3'])).output.status).toBe('sat')
    expect((await solve(solver, ['Pr(A) > 1'])).output.status).toBe('unsat')
  }, 60_000)

  test('time spent before the solve starts counts against the limit', async () => {
    const z3 = await real_z3()
    const solver = new WrappedSolver(z3, async () => z3)
    const { constraints, tt } = problem(HARD)
    const start = performance.now()
    const result = await within(10_000, solver.solve(classic_input(tt, constraints), 1500, undefined, undefined, [], { kind: 'direct' }, { started: start - 1000 }))
    expect(result).toMatchObject({ status: 'unknown', reason: 'timeout' })
    expect(performance.now() - start).toBeLessThan(500 + LATE_MS)
  }, 60_000)

  test('a worker error ends the solve at once with the solver-failed message and loads a fresh Z3', async () => {
    const dying = fake_z3(undefined)
    const fresh = fake_z3('unsat')
    let inits = 0
    const solver = new WrappedSolver(dying.z3, async () => { inits++; return fresh.z3 })
    const pending = solver.solve('', 60_000)
    await sleep(30)
    dying.worker.onerror?.({ message: 'Uncaught RangeError: Maximum call stack size exceeded' })
    const result = await within(1000, pending)
    expect(result.status).toBe('exception')
    if (result.status !== 'exception') return
    expect(z3_integration.SOLVER_FAILED_PREFIX).toBe('The solver stopped unexpectedly')
    expect(result.message.startsWith('The solver stopped unexpectedly')).toBe(true)
    expect(result.message).toContain('stack')
    await sleep(20)
    expect(inits).toBe(1)
    expect(dying.calls.terminated).toBeGreaterThanOrEqual(1)
    expect(await within(3000, solver.solve('', 1000))).toEqual({ status: 'unsat' })
  })

  test('when Z3 fails during a short attempt, the fallback input still runs on the fresh Z3', async () => {
    const dying = fake_z3(undefined)
    const fresh = fake_z3('unsat')
    const solver = new WrappedSolver(dying.z3, async () => fresh.z3)
    const attempt: SolverAttempt = { smtlib: '', strategy: { tactic: 'default' }, ms: 5000 }
    const pending = solver.solve('', 60_000, undefined, undefined, [attempt])
    await sleep(30)
    dying.worker.onerror?.({ message: 'Aborted(Cannot enlarge memory arrays to size 2273456128 bytes (OOM))' })
    expect(await within(3000, pending)).toEqual({ status: 'unsat' })
    expect(fresh.calls.checks).toBe(1)
  })

  test('with the real Z3, the death of its worker thread is noticed and the next solve works', async () => {
    const z3 = await real_z3()
    const solver = new WrappedSolver(z3, real_z3)
    const { constraints, tt } = problem(HARD)
    const pending = solver.solve(classic_input(tt, constraints), 30_000)
    await sleep(500)
    const workers = (z3 as unknown as { em: { PThread: { runningWorkers: { onerror(event: unknown): void }[] } } }).em.PThread.runningWorkers
    expect(workers.length).toBeGreaterThan(0)
    try {
      // What the browser delivers when Z3's thread overflows its stack.
      workers[0].onerror({ message: 'Uncaught RangeError: Maximum call stack size exceeded' })
    } catch {
      // Emscripten's own handler rethrows; ours does not.
    }
    const result = await within(3000, pending)
    expect(result.status).toBe('exception')
    if (result.status !== 'exception') return
    expect(result.message).toBe('The solver stopped unexpectedly: Z3 ran out of stack space.')
    expect((await within(20_000, solve(solver, ['Pr(A) = 1/2', 'Pr(B | A) = 1/3']))).output.status).toBe('sat')
  }, 60_000)

  test('a cancel returns cancelled as soon as the fresh Z3 is loaded, without waiting for a call that cannot return', async () => {
    const stuck = fake_z3(undefined)
    const solver = new WrappedSolver(stuck.z3, async () => { await sleep(30); return fake_z3('unsat').z3 })
    const ac = new AbortController()
    const start = performance.now()
    const pending = solver.solve('', 60_000, ac.signal, async () => undefined)
    setTimeout(() => ac.abort(), 20)
    expect(await within(6000, pending)).toEqual({ status: 'cancelled' })
    expect(performance.now() - start).toBeLessThan(1500)
    expect(stuck.calls.terminated).toBe(1)
  }, 20_000)

  test('a solve started while Z3 is being reloaded waits for the fresh instance', async () => {
    const old = fake_z3(undefined)
    const fresh = fake_z3('unsat')
    const solver = new WrappedSolver(old.z3, async () => { await sleep(50); return fresh.z3 })
    void (solver as unknown as { reinitialize(): Promise<void> }).reinitialize()
    expect(await within(3000, solver.solve('', 2000))).toEqual({ status: 'unsat' })
    expect(old.calls.checks).toBe(0)
  })

  test('a solver input too large for Z3 is refused, and Z3 keeps working', async () => {
    const z3 = await real_z3()
    const solver = new WrappedSolver(z3, async () => z3)
    const { constraints, tt } = problem(['Pr(A) = 1/3'])
    const classic = classic_input(tt, constraints)
    // An SMT-LIB comment line of 22 MiB: more than Z3's 20 MB stack holds.
    const huge = `; ${'x'.repeat(22 * 1024 * 1024)}\n${classic}`
    const skipped = await within(20_000, solver.solve(classic, 10_000, undefined, undefined, [{ smtlib: huge, strategy: { tactic: 'default' }, ms: 1000 }]))
    expect(skipped.status).toBe('sat')
    const refused = await within(20_000, solver.solve(huge, 10_000))
    expect(refused.status).toBe('exception')
    if (refused.status !== 'exception') return
    expect(refused.message).toContain('too large')
    expect(huge.length).toBeGreaterThan(z3_integration.MAX_SOLVER_INPUT_BYTES)
    expect((await solve(solver, ['Pr(A) = 1/2', 'Pr(B | A) = 1/3'])).output.status).toBe('sat')
  }, 60_000)

  // What Z3 throws on the calling thread when reading an input exhausts its memory.
  const OOM = 'Aborted(Cannot enlarge memory arrays to size 2147487744 bytes (OOM). Either (1) compile with -sINITIAL_MEMORY=X ...)'

  test('a fatal Z3 abort while reading the input ends the solve without another call into that instance', async () => {
    const dying = fake_z3('unsat', OOM)
    const fresh = fake_z3('unsat')
    let inits = 0
    const solver = new WrappedSolver(dying.z3, async () => { inits++; return fresh.z3 })
    const errors = vi.spyOn(console, 'error').mockImplementation(() => {})
    try {
      const result = await within(3000, solver.solve('', 5000))
      expect(result).toEqual({ status: 'exception', message: 'The solver stopped unexpectedly: Z3 ran out of memory.' })
      // With the real Z3, releasing the solver after the abort never returns.
      expect(dying.calls.released).toBe(0)
      expect(dying.calls.checks).toBe(0)
      // Nor can anything else call into the dead instance: z3-solver's
      // finalizers would, when its objects are garbage-collected.
      expect(() => dying.z3.Z3.solver_dec_ref()).toThrow('shut down')
      expect(dying.calls.low_level).toBe(0)
      expect(dying.calls.terminated).toBeGreaterThanOrEqual(1)
      await sleep(20)
      expect(inits).toBe(1)
      expect(await within(3000, solver.solve('', 1000))).toEqual({ status: 'unsat' })
      expect(fresh.calls.released).toBe(1)
    } finally {
      errors.mockRestore()
    }
  })

  test('after such an abort in a short attempt, the fallback input runs on the fresh Z3', async () => {
    const dying = fake_z3('unsat', OOM)
    const fresh = fake_z3('unsat')
    const solver = new WrappedSolver(dying.z3, async () => fresh.z3)
    const errors = vi.spyOn(console, 'error').mockImplementation(() => {})
    try {
      const attempt: SolverAttempt = { smtlib: '', strategy: { tactic: 'default' }, ms: 5000 }
      expect(await within(3000, solver.solve('', 5000, undefined, undefined, [attempt]))).toEqual({ status: 'unsat' })
      expect(dying.calls.released).toBe(0)
      expect(fresh.calls.checks).toBe(1)
    } finally {
      errors.mockRestore()
    }
  })

  test('an input that Z3 merely rejects is an ordinary error: the solver is released and Z3 is kept', async () => {
    const z3 = fake_z3('unsat', '(error "line 1 column 2: invalid command")')
    let inits = 0
    const solver = new WrappedSolver(z3.z3, async () => { inits++; return fake_z3('unsat').z3 })
    const errors = vi.spyOn(console, 'error').mockImplementation(() => {})
    try {
      expect(await within(3000, solver.solve('', 1000))).toEqual({ status: 'exception', message: '(error "line 1 column 2: invalid command")' })
      expect(z3.calls.released).toBe(1)
      expect(inits).toBe(0)
      z3.z3.Z3.solver_dec_ref()
      expect(z3.calls.low_level).toBe(1)
    } finally {
      errors.mockRestore()
    }
  })

  test('with the real Z3, an input that exhausts Z3 while it is read ends with the solver-failed message and a working Z3', async () => {
    // Before the fix this blocked the calling thread for good (releasing the
    // solver after the abort never returns), so there it hangs, not fails.
    const z3 = await real_z3()
    let inits = 0
    const solver = new WrappedSolver(z3, async () => { inits++; return await real_z3() })
    const { constraints, tt } = problem(['Pr(A) = 1/3'])
    const classic = classic_input(tt, constraints)
    // One term nested 1.2 million deep: 9 MiB, under the size limit, and more
    // than Z3's parser has memory for.
    const depth = 1_200_000
    const deep = `${classic}\n(assert (>= ${'(+ a_1 '.repeat(depth)}0.0${')'.repeat(depth)} 0.0))`
    expect(deep.length).toBeLessThan(16 * 1024 * 1024)
    const errors = vi.spyOn(console, 'error').mockImplementation(() => {})
    try {
      const result = await within(60_000, solver.solve(deep, 30_000))
      expect(result.status).toBe('exception')
      if (result.status !== 'exception') return
      expect(result.message.startsWith('The solver stopped unexpectedly: Z3 ran out of ')).toBe(true)
      const next = await within(30_000, solver.solve(classic, 10_000))
      expect(next.status).toBe('sat')
      expect(inits).toBe(1)
      // The dead instance's objects are garbage now. Freeing them must not
      // reach into it (z3-solver does that from its finalizers).
      for (let round = 0; round < 10; round++) {
        let junk: unknown[] = Array.from({ length: 200_000 }, (_, index) => ({ index }))
        junk = []
        expect(junk.length).toBe(0)
        await sleep(20)
      }
      expect((await within(30_000, solver.solve(classic, 10_000))).status).toBe('sat')
    } finally {
      errors.mockRestore()
    }
  }, 120_000)

  test('with a 1-second limit the short attempts keep to their quarter and the last input gets the rest', async () => {
    // Every attempt costs a tenth of a second whatever its own limit is, as
    // starting Z3 on a real input does.
    const z3 = fake_z3(undefined, undefined, async (input) => {
      if (input === 'last') return 'unsat'
      await sleep(100)
      return 'unknown'
    })
    const solver = new WrappedSolver(z3.z3, async () => z3.z3)
    const attempts: SolverAttempt[] = Array.from({ length: 12 }, (_, index) => ({ smtlib: `short ${index}`, strategy: { tactic: 'default' }, ms: 1000 }))
    expect(await within(5000, solver.solve('last', 1000, undefined, undefined, attempts))).toEqual({ status: 'unsat' })
    // The short attempts stop once a quarter of the limit (250 ms) is used.
    const last = z3.calls.timeouts[z3.calls.timeouts.length - 1]
    expect(last.input).toBe('last')
    expect(last.ms).toBeGreaterThanOrEqual(500)
    expect(z3.calls.checks).toBeGreaterThanOrEqual(2)
    expect(z3.calls.checks).toBeLessThanOrEqual(5)
    // Each got its scaled share of the 250 ms, and never less than 20 ms.
    for (const short of z3.calls.timeouts.slice(0, -1)) {
      expect(short.ms).toBeGreaterThanOrEqual(20)
      expect(short.ms).toBeLessThanOrEqual(250)
    }
  })
})

// How late after its limit a solve on the real Z3 may answer in these tests.
// The solve aims at 0.4 s (see LIMIT_GRACE_MS and LIMIT_SETTLE_MS); the rest
// is room for a busy machine. Before the fixes these ran for a minute or more.
const LATE_MS = 1500

describe('working out a model counts against the time limit', () => {
  test('a slow projective normalization ends at the limit instead of running for a minute', async () => {
    const z3 = await real_z3()
    const solver = new WrappedSolver(z3, async () => z3)
    const start = performance.now()
    const { output } = await within(30_000, solve(solver, [
      'Pr(A & B)^2 = 2 * Pr(A & ~B)^2',
      'Pr(~A & B)^3 = 3 * Pr(A & ~B)^3',
      'Pr(~A & ~B)^5 = 5 * Pr(A & ~B)^5',
    ], { regular: true, timeout_ms: 3000 }))
    expect(performance.now() - start).toBeLessThan(3000 + LATE_MS)
    // Working out this model takes about a minute, so the limit ends it:
    // never a cancel, never an overrun.
    expect(output).toMatchObject({ status: 'unknown', reason: 'timeout' })
  }, 60_000)

  test('lifting across seven irrational cliques ends at the limit', async () => {
    const z3 = await real_z3()
    const solver = new WrappedSolver(z3, async () => z3)
    const start = performance.now()
    // Z3 answers the reduced input at once; the 128 state values take minutes.
    const { output } = await within(30_000, solve(solver, ['Pr(A)^2 = 1/2', 'Pr(B)^2 = 1/3', 'Pr(C)^2 = 1/5', 'Pr(D)^2 = 1/7', 'Pr(E)^2 = 1/11', 'Pr(F)^2 = 1/13', 'Pr(G)^2 = 1/17'], { timeout_ms: 1000 }))
    expect(performance.now() - start).toBeLessThan(1000 + LATE_MS)
    expect(output).toEqual({ status: 'unknown', reason: 'timeout', found_sat: true })
  }, 60_000)

  test('reading high-degree model values ends at the limit', async () => {
    const z3 = await real_z3()
    const solver = new WrappedSolver(z3, async () => z3)
    const start = performance.now()
    const { output } = await within(30_000, solve(solver, ['Pr(A)^16 = 1/2', 'Pr(B)^16 = 1/3'], { timeout_ms: 2000 }))
    expect(performance.now() - start).toBeLessThan(2000 + LATE_MS)
    // Z3 answers SAT in a twentieth of a second; the values take minutes.
    expect(output).toEqual({ status: 'unknown', reason: 'timeout', found_sat: true })
  }, 60_000)
})

describe('evaluating in a model', () => {
  test('exact arithmetic on irrational values never blocks the calling thread and is bounded', async () => {
    const z3 = await real_z3()
    const solver = new WrappedSolver(z3, async () => z3)
    // Z3 answers at once; summing the model's states exactly then takes seconds.
    const { tt, output } = await solve(solver, ['Pr(A)^6 = 1/2', 'Pr(B)^6 = 1/3'])
    expect(output.status).toBe('sat')
    if (output.status !== 'sat') return
    const start = performance.now()
    const { value, blocked_ms } = await longest_block(() => output.evaluate(tt, parse('Pr(A v B)'), { limit_ms: 300 }))
    expect(blocked_ms).toBeLessThan(1000)
    expect(performance.now() - start).toBeLessThan(300 + LATE_MS)
    // The deadline still applies, but the interval certifies the decimal.
    const union = 1 - (1 - Math.pow(1/2, 1/6)) * (1 - Math.pow(1/3, 1/6))
    expect(value).toEqual({ tag: 'approximation', decimal: union.toFixed(4) })
    expect(z3_integration.EVALUATE_LIMIT_MS).toBe(2000)
    // What can be evaluated quickly still is, and exactly, after a time-out.
    expect(await output.evaluate(tt, parse('Pr(A)^6 = 1/2'))).toEqual({ tag: 'bool-result', result: true })
    expect(await output.evaluate(tt, parse('Pr(A)^6 = 1/3'))).toEqual({ tag: 'bool-result', result: false })
    expect(await output.evaluate(tt, parse('1/3 + 1/6'))).toEqual({ tag: 'result', result: { tag: 'rational', numerator: { tag: 'literal', value: 1 }, denominator: { tag: 'literal', value: 2 } } })
  }, 60_000)

  test('a lifted model with irrational values in four cliques can be queried without freezing', async () => {
    const z3 = await real_z3()
    const solver = new WrappedSolver(z3, async () => z3)
    const { tt, output } = await solve(solver, ['Pr(A)^2 = 1/2', 'Pr(B)^2 = 1/3', 'Pr(C)^2 = 1/5', 'Pr(D)^2 = 1/7'])
    expect(output.status).toBe('sat')
    if (output.status !== 'sat') return
    const { value, blocked_ms } = await within(10_000, longest_block(() => output.evaluate(tt, parse('Pr(A)'), { limit_ms: 500 })))
    expect(blocked_ms).toBeLessThan(400)
    // Recover the original exact marginal instead of summing eight roots.
    const root = (n: number) => ({ tag: 'result', result: { tag: 'generic-root-obj', degree: 2, coefficients: [n, 0, -1], index: 2 } })
    expect(value).toEqual(root(2))
    for (const [letter, n] of [['B', 3], ['C', 5], ['D', 7]] as const) {
      expect(await output.evaluate(tt, parse(`Pr(${letter})`))).toEqual(root(n))
    }
    expect(await output.evaluate(tt, parse('Pr(A)^2 = 1/2'))).toEqual({ tag: 'bool-result', result: true })
    expect(await output.evaluate(tt, parse('Pr(A) + Pr(~A) = 1'))).toEqual({ tag: 'bool-result', result: true })
    // Even the most complicated rows retain the exact polynomial and root index.
    for (const [i, row] of Object.values(output.state_assignments).entries()) {
      if (i === 0) continue
      const mass = [2, 3, 5, 7].reduce((p, n, j) => p * ((i & (8 >> j)) ? 1 - 1 / Math.sqrt(n) : 1 / Math.sqrt(n)), 1)
      expect(row).toMatchObject({ tag: 'generic-root-obj', decimal: mass.toFixed(4) })
    }
    expect(output.state_assignments[1]).toMatchObject({ degree: 4, coefficients: [3675, 0, -280, 0, 3], index: 3 })
    const single = await output.evaluate(tt, parse('Pr(A & B & C & D)'))
    expect(single).toEqual({ tag: 'result', result: { tag: 'generic-root-obj', degree: 2, coefficients: [210, 0, -1], index: 2 } })
  }, 60_000)

  test.each([false, true])('conditional queries use this model’s factorization (Regular %s)', async regular => {
    const solver = new WrappedSolver(await real_z3(), real_z3)
    const { tt, output } = await solve(solver, ['Pr(A)^2 = 1/2', 'Pr(B)^2 = 1/3', 'Pr(C)^2 = 1/5', 'Pr(D)^2 = 1/7'], { regular })
    if (output.status !== 'sat') throw new Error(output.status)
    const evaluate = (line: string) => output.evaluate(tt, parse(line), { limit_ms: 500 })
    for (const line of ['Pr(A | C <-> D)', 'Pr(A | B <-> (C & D))', 'Pr(A | C v ~D)']) {
      expect(await evaluate(line), line).toEqual({tag: 'result', result: { tag: 'generic-root-obj', degree: 2, coefficients: [2, 0, -1], index: 2 }})
      expect(await evaluate(line + ' = Pr(A)'), line).toEqual({ tag: 'bool-result', result: true })
    }
    expect(await evaluate('Pr(C <-> D)')).toMatchObject({ tag: 'result', result: { decimal: '0.5129' } })
    expect(await evaluate('Pr(A <-> B | C <-> D)')).toMatchObject({ tag: 'result', result: { decimal: '0.5320' } })
    expect(await evaluate('Pr(A | A) = 1')).toEqual({ tag: 'bool-result', result: true })
    expect(await evaluate('Pr(A | C & ~C)')).toEqual({ tag: 'div0' })
    expect(await evaluate('Pr(A | C & ~C) = Pr(A)')).toMatchObject({ tag: 'bool-result', result: false, undefined_terms: true })
    const overlap = await evaluate('Pr(A | A <-> (C & D))')
    const a = Math.sqrt(1/2), cd = Math.sqrt(1/35)
    const expected = a*cd / (a*cd + (1-a)*(1-cd))
    expect(overlap.tag === 'result' && overlap.result.tag === 'generic-root-obj' ? overlap.result.decimal :
      overlap.tag === 'approximation' ? overlap.decimal : undefined).toBe(expected.toFixed(4))
  })

  test('zero-mass and correlated events cannot be cancelled', async () => {
    const solver = new WrappedSolver(await real_z3(), real_z3)
    const { tt, output } = await solve(solver, ['Pr(A)^2 = 1/2', 'Pr(B) = 0', 'Pr(C | A) = 1/4', 'Pr(C | ~A) = 3/4'])
    if (output.status !== 'sat') throw new Error(output.status)
    expect(await output.evaluate(tt, parse('Pr(A | B)'))).toEqual({ tag: 'div0' })
    expect(await output.evaluate(tt, parse('Pr(C | A) = 1/4'))).toEqual({ tag: 'bool-result', result: true })
    expect(await output.evaluate(tt, parse('Pr(C | A) = Pr(C)'))).toEqual({ tag: 'bool-result', result: false })
  })

  test('a partial bucket still uses individual rows and a shared marginal is counted once', async () => {
    const solver = new WrappedSolver(await real_z3(), real_z3)
    const { tt, output } = await solve(solver, ['Pr(A)^2 = 1/2', 'Pr(A & B) = 1/4', 'Pr(A & C) = 1/5'])
    if (output.status !== 'sat') throw new Error(output.status)
    for (const line of ['Pr(A)^2 = 1/2', 'Pr(A & B) = 1/4', 'Pr(A & C) = 1/5',
      'Pr(A & B & C) * Pr(A) = 1/20', 'Pr(~A & B) = Pr(~A)/2', 'Pr(B | A) * Pr(A) = 1/4']) {
      expect(await output.evaluate(tt, parse(line)), line).toEqual({ tag: 'bool-result', result: true })
    }
  })

  test('direct algebraic values use the signed root and keep their exact identity', async () => {
    const solver = new WrappedSolver(await real_z3(), real_z3)
    const { tt, output } = await solve(solver, ['x^4 = 1/2', 'x < 0'])
    if (output.status !== 'sat') throw new Error(output.status)
    expect(output.variable_assignments.x).toMatchObject({ tag: 'generic-root-obj', decimal: '-0.8409', index: 1 })
    expect(await output.evaluate(tt, parse('x^4 = 1/2'))).toEqual({ tag: 'bool-result', result: true })
    expect(await output.evaluate(tt, parse('x = -0.8409'))).toEqual({ tag: 'bool-result', result: false })
    expect(await output.evaluate(tt, parse('-x'))).toMatchObject({ tag: 'result', result: { decimal: '0.8409', index: 2 } })
  })

  test('a comparison that Z3 leaves undecided is reported as such, never as false', async () => {
    const z3 = await real_z3()
    const solver = new WrappedSolver(z3, async () => z3)
    // Z3 does not combine algebraic numbers of degree above 64.
    const { tt, output } = await solve(solver, ['Pr(A)^65 = 1/2'])
    expect(output.status).toBe('sat')
    if (output.status !== 'sat') return
    // The model is still shown: both states have a value.
    expect(output.state_assignments[0]).toBeDefined()
    expect(output.state_assignments[1]).toBeDefined()
    // The constraint is true in the model, and Z3 5.5.0 does not work that
    // out. (A Z3 that does would make `true` and `false` the right answers
    // for these two; `false` for the first is the defect.)
    const undecided = { tag: 'not-evaluated', reason: 'undecided', message: 'could not be evaluated exactly (Z3 left it undecided)' }
    expect(await output.evaluate(tt, parse('Pr(A)^65 = 1/2'))).toEqual(undecided)
    expect(await output.evaluate(tt, parse('~(Pr(A)^65 = 1/2)'))).toEqual(undecided)
    // The narrow interval settles a strict inequality and a rounded
    // complement, even though the equality above is still undecided.
    expect(await output.evaluate(tt, parse('1 / (Pr(A) * Pr(A)) > 0'))).toEqual({ tag: 'bool-result', result: true })
    expect(await output.evaluate(tt, parse('Pr(~A)'))).toEqual({ tag: 'approximation', decimal: '0.0106' })
    // What Z3 does settle is still answered.
    expect(await output.evaluate(tt, parse('Pr(A) > 0'))).toEqual({ tag: 'bool-result', result: true })
    expect(await output.evaluate(tt, parse('Pr(A)'))).toMatchObject({ tag: 'result', result: { tag: 'generic-root-obj', degree: 65, index: 1 } })
    // In the model table the second state is one minus the first, left as
    // that expression; it has a readable form for the page to print.
    expect(output.state_assignments[0]).toMatchObject({ tag: 'generic-root-obj', degree: 65, index: 1 })
    const last = output.state_assignments[1]
    expect(last.tag).toBe('unknown')
    if (last.tag !== 'unknown') return
    expect(z3_integration.unevaluated_value_text(last.s)).toBe('1 - Root #1 of (2*x^65 - 1)')
  }, 60_000)

  test('a value Z3 left unevaluated is printed as an exact, readable expression', () => {
    const text = (sexpr: string): string => z3_integration.unevaluated_value_text(parse_s(sexpr))
    expect(text('(+ 1.0 (* (- 1.0) (root-obj (+ (* 2 (^ x 65)) (- 1)) 1)))')).toBe('1 - Root #1 of (2*x^65 - 1)')
    expect(text('(+ 1.0 (* (- 1.0) (root-obj (+ (* 2 (^ x 65)) (- 1)) 1)) (* (- (/ 1.0 3.0)) (root-obj (+ (^ x 70) (* (- 3) x) 1) 2)))'))
      .toBe('1 - Root #1 of (2*x^65 - 1) - 1/3*Root #2 of (x^70 - 3*x + 1)')
    expect(text('(+ (root-obj (+ (* 210 (^ x 3)) (- 1)) 1) (root-obj (+ (^ x 81) (* (- 3) (^ x 78)) (- x) 5) 1))')).toBe('Root #1 of (210*x^3 - 1) + Root #1 of (x^81 - 3*x^78 - x + 5)')
    // Coefficients beyond the range of a double keep every digit.
    expect(text('(- (root-obj (+ (* 125336384512966690329633712768554687500000000 (^ x 81)) (- 1)) 1))')).toBe('-Root #1 of (125336384512966690329633712768554687500000000*x^81 - 1)')
    expect(text('(* 2.0 (root-obj (+ (^ x 3) (- 2)) 1) (root-obj (+ (^ x 2) (- 2)) 2))')).toBe('2*Root #1 of (x^3 - 2)*Root #2 of (x^2 - 2)')
    expect(text('(+ (/ 1.0 2.0) (* (- 2.0) (^ (root-obj (+ (^ x 3) (- 2)) 1) 2.0)))')).toBe('1/2 - 2*(Root #1 of (x^3 - 2))^2')
    expect(text('(/ (+ 1.0 (root-obj (+ (^ x 3) (- 2)) 1)) (* 3.0 (root-obj (+ (^ x 3) (- 2)) 1)))')).toBe('(1 + Root #1 of (x^3 - 2))/(3*Root #1 of (x^3 - 2))')
    expect(text('(* (- 1.0) (+ 1.0 (root-obj (+ (^ x 3) (- 2)) 1)))')).toBe('-(1 + Root #1 of (x^3 - 2))')
    expect(text('(- 1.0 (- (/ 1.0 3.0)) (+ a_1 2.0))')).toBe('1 + 1/3 - (a_1 + 2)')
    // Plain numbers, and anything not recognized (as Z3 printed it, never quoted).
    expect(text('(/ 1.0 3.0)')).toBe('1/3')
    expect(text('(- 12.0)')).toBe('-12')
    expect(text('(foo 1.0 x)')).toBe('(foo 1.0 x)')
    expect(text('(+ 1.0 (foo 1.0 x))')).toBe('1 + (foo 1.0 x)')
  })

  test('rational models are evaluated exactly, with undefined terms flagged', async () => {
    const z3 = await real_z3()
    const solver = new WrappedSolver(z3, async () => z3)
    const { tt, output } = await solve(solver, ['Pr(A & B) = 1/8', 'Pr(A & ~B) = 3/8', 'Pr(~A & B) = 0', 'x = 3'])
    expect(output.status).toBe('sat')
    if (output.status !== 'sat') return
    const rational = (n: number, d: number): ModelAssignmentOutput => ({ tag: 'rational', numerator: { tag: 'literal', value: n }, denominator: { tag: 'literal', value: d } })
    expect(await output.evaluate(tt, parse('Pr(A)'))).toEqual({ tag: 'result', result: rational(1, 2) })
    expect(await output.evaluate(tt, parse('Pr(~A & ~B)'))).toEqual({ tag: 'result', result: rational(1, 2) })
    expect(await output.evaluate(tt, parse('Pr(B | A) * x'))).toEqual({ tag: 'result', result: rational(3, 4) })
    expect(await output.evaluate(tt, parse('Pr(A | B) = 1'))).toEqual({ tag: 'bool-result', result: true })
    expect(await output.evaluate(tt, parse('Pr(A | B & ~A)'))).toEqual({ tag: 'div0' })
    expect(await output.evaluate(tt, parse('Pr(A | B & ~A) = 0'))).toEqual({ tag: 'bool-result', result: false, undefined_terms: true })
    expect(await output.evaluate(tt, parse('~(Pr(A | B & ~A) = 0)'))).toEqual({ tag: 'bool-result', result: false, undefined_terms: true })
    expect(await output.evaluate(tt, parse('Pr(A) = 1/2 v Pr(A | B & ~A) = 0'))).toEqual({ tag: 'bool-result', result: true, undefined_terms: true })
    expect(await output.evaluate(tt, parse('Pr(A | B & ~A) = 0 -> Pr(A) = 1'))).toEqual({ tag: 'bool-result', result: true, undefined_terms: true })
    expect(await output.evaluate(tt, parse('1 / (Pr(A) - 1/2)'))).toEqual({ tag: 'div0' })
    expect(await output.evaluate(tt, parse('Pr(C)'))).toMatchObject({ tag: 'undeclared-vars' })
  }, 60_000)

  test('a model cannot be evaluated once its Z3 instance has been replaced', async () => {
    const z3 = await real_z3()
    const solver = new WrappedSolver(z3, real_z3)
    const { tt, output } = await solve(solver, ['Pr(A) = 1/2'])
    expect(output.status).toBe('sat')
    if (output.status !== 'sat') return
    await (solver as unknown as { reinitialize(): Promise<void> }).reinitialize()
    expect(await within(3000, output.evaluate(tt, parse('Pr(A)')))).toMatchObject({ tag: 'not-evaluated', reason: 'unavailable' })
  }, 60_000)

  const half: ModelAssignmentOutput = { tag: 'rational', numerator: { tag: 'literal', value: 1 }, denominator: { tag: 'literal', value: 2 } }
  // How a Z3 call that an evaluation stopped waiting for looks to the solver:
  // still in flight on the current instance.
  const call_in_flight = (solver: WrappedSolver, call: Promise<unknown>): void => {
    void (solver as unknown as { track(call: Promise<unknown>): Promise<unknown> }).track(call)
  }

  test('an evaluation waits for a Z3 call that an earlier one gave up on, and then answers exactly', async () => {
    const z3 = await real_z3()
    const solver = new WrappedSolver(z3, async () => z3)
    const { tt, output } = await solve(solver, ['Pr(A) = 1/2'])
    expect(output.status).toBe('sat')
    if (output.status !== 'sat') return
    call_in_flight(solver, sleep(300))
    const start = performance.now()
    // Not "the solver is busy; press Find Model again": the model is still good.
    expect(await within(5000, output.evaluate(tt, parse('Pr(A)')))).toEqual({ tag: 'result', result: half })
    expect(performance.now() - start).toBeGreaterThanOrEqual(250)
    expect(await within(5000, output.evaluate(tt, parse('Pr(A) > 1/3')))).toEqual({ tag: 'bool-result', result: true })
  }, 60_000)

  test('an evaluation queued behind a stalled call can still use the saved model', async () => {
    const z3 = await real_z3()
    const solver = new WrappedSolver(z3, async () => z3)
    const { tt, output } = await solve(solver, ['Pr(A) = 1/2'])
    expect(output.status).toBe('sat')
    if (output.status !== 'sat') return
    call_in_flight(solver, new Promise(() => {}))
    const start = performance.now()
    expect(await within(5000, output.evaluate(tt, parse('Pr(A)'), { limit_ms: 200 }))).toEqual({ tag: 'approximation', decimal: '0.5000' })
    expect(performance.now() - start).toBeGreaterThanOrEqual(190)
  }, 60_000)

  test('an evaluation asked for during a solve stands back and does not disturb the solve', async () => {
    const z3 = await real_z3()
    const solver = new WrappedSolver(z3, async () => z3)
    const { tt, output } = await solve(solver, ['Pr(A) = 1/2'])
    expect(output.status).toBe('sat')
    if (output.status !== 'sat') return
    const start = performance.now()
    const hard = solve(solver, HARD, { timeout_ms: 1500 })
    // At several moments, so that some fall between two solver attempts.
    for (const wait of [5, 60, 150, 300]) {
      await sleep(wait)
      const asked = performance.now()
      expect(await output.evaluate(tt, parse('Pr(A)'), { limit_ms: 100 })).toMatchObject({ tag: 'not-evaluated', reason: 'unavailable' })
      // At once: it does not wait for the solve, or for its own 100 ms limit.
      expect(performance.now() - asked).toBeLessThan(90)
    }
    expect((await within(10_000, hard)).output).toMatchObject({ status: 'unknown', reason: 'timeout' })
    // The solve ran to its limit: no evaluation interrupted it.
    expect(performance.now() - start).toBeGreaterThanOrEqual(1400)
  }, 60_000)

  test('a solve started while evaluations are waiting does not wait for them, and Z3 is not reloaded', async () => {
    const z3 = await real_z3()
    let inits = 0
    const solver = new WrappedSolver(z3, async () => { inits++; return await real_z3() })
    const { tt, output } = await solve(solver, ['Pr(A)^6 = 1/2', 'Pr(B)^6 = 1/3'])
    expect(output.status).toBe('sat')
    if (output.status !== 'sat') return
    // The first takes seconds; the other two wait for their turn.
    const rows = [output.evaluate(tt, parse('Pr(A v B)')), output.evaluate(tt, parse('Pr(A v B) > 1/2')), output.evaluate(tt, parse('Pr(A) > 1/2'))]
    await sleep(100)
    const next = await within(20_000, solve(solver, ['Pr(A) = 1/2', 'Pr(B | A) = 1/3']))
    expect(next.output.status).toBe('sat')
    // Before the fix the waiting evaluations kept Z3 busy, and the solve gave
    // up on that instance after a second and loaded a new one.
    expect(inits).toBe(0)
    for (const row of await within(5000, Promise.all(rows))) {
      expect(row).toMatchObject({ tag: 'not-evaluated', reason: 'unavailable' })
    }
  }, 60_000)
})

describe('a model from a reduced solver input is checked before it is shown', () => {
  // An input whose only model (a_1 = 1/4) violates `Pr(A) > 1/2`.
  const WRONG: SolverAttempt = { smtlib: '(declare-const a_1 Real)\n(assert (= a_1 (/ 1.0 4.0)))', strategy: { tactic: 'default' }, ms: 2000 }

  const a_is_likely = async (tt: TruthTable, output: WrappedSolverResult): Promise<unknown> =>
    output.status === 'sat' ? await output.evaluate(tt, parse('Pr(A) > 1/2')) : output.status

  test('WrappedSolver.solve discards a model that fails the check and lets the next input decide', async () => {
    const z3 = await real_z3()
    const solver = new WrappedSolver(z3, async () => z3)
    const { constraints, tt } = problem(['Pr(A) > 1/2'])
    const errors = vi.spyOn(console, 'error').mockImplementation(() => {})
    try {
      const quarter: ModelAssignmentOutput = { tag: 'rational', numerator: { tag: 'literal', value: 1 }, denominator: { tag: 'literal', value: 4 } }
      const output = await solver.solve(classic_input(tt, constraints), 10_000, undefined, undefined, [WRONG], { kind: 'direct' }, {
        // Refuses exactly the model of WRONG.
        check_model: (states) => JSON.stringify(states[0]) !== JSON.stringify(quarter),
      })
      expect(await a_is_likely(tt, output)).toEqual({ tag: 'bool-result', result: true })
      expect(errors.mock.calls.some((call) => String(call[0]).includes('Discarding a model'))).toBe(true)
    } finally {
      errors.mockRestore()
    }
  }, 60_000)

  test('pr_sat_wrapped never shows a model that violates the constraints (SAT problem)', async () => {
    const z3 = await real_z3()
    const solver = new WrappedSolver(z3, async () => z3)
    const errors = vi.spyOn(console, 'error').mockImplementation(() => {})
    injected.attempt = WRONG
    try {
      const { tt, output } = await solve(solver, ['Pr(A) > 1/2'])
      expect(await a_is_likely(tt, output)).toEqual({ tag: 'bool-result', result: true })
    } finally {
      injected.attempt = undefined
      errors.mockRestore()
    }
  }, 60_000)

  // An input with no model at all, whatever the constraints are.
  const WRONG_UNSAT: SolverAttempt = { smtlib: '(declare-const a_1 Real)\n(assert (< a_1 0.0))\n(assert (> a_1 1.0))', strategy: { tactic: 'default' }, ms: 2000 }

  test('once a model has failed the check no other alternative input is trusted: the classic input decides', async () => {
    const z3 = await real_z3()
    const solver = new WrappedSolver(z3, async () => z3)
    const { constraints, tt } = problem(['Pr(A) > 1/2'])
    const translated = translate(tt, constraints)
    const classic = classic_input(tt, constraints)
    const check_model: z3_integration.ModelCheck = (states, variable) => z3_integration.model_satisfies_constraints(tt, translated, false, states, variable)
    const errors = vi.spyOn(console, 'error').mockImplementation(() => {})
    try {
      // A wrong UNSAT cannot be checked, so after the wrong SAT it must not get to answer.
      const as_attempt = await solver.solve(classic, 10_000, undefined, undefined, [WRONG, WRONG_UNSAT], { kind: 'direct' }, { check_model })
      expect(await a_is_likely(tt, as_attempt)).toEqual({ tag: 'bool-result', result: true })
      const with_classic = await solver.solve(classic, 10_000, undefined, undefined, [WRONG, WRONG_UNSAT], { kind: 'direct' }, { check_model, classic_input: classic })
      expect(await a_is_likely(tt, with_classic)).toEqual({ tag: 'bool-result', result: true })
      // The same when the wrong UNSAT is the reduced fallback input.
      const as_fallback = await solver.solve(WRONG_UNSAT.smtlib, 10_000, undefined, undefined, [WRONG], { kind: 'direct' }, { check_model, classic_input: classic })
      expect(await a_is_likely(tt, as_fallback)).toEqual({ tag: 'bool-result', result: true })
      // And through the page's entry point.
      injected.attempt = [WRONG, WRONG_UNSAT]
      const { output } = await solve(solver, ['Pr(A) > 1/2'])
      expect(await a_is_likely(tt, output)).toEqual({ tag: 'bool-result', result: true })
    } finally {
      injected.attempt = undefined
      errors.mockRestore()
    }
  }, 60_000)

  test('pr_sat_wrapped never shows a model that violates the constraints (UNSAT problem)', async () => {
    const z3 = await real_z3()
    const solver = new WrappedSolver(z3, async () => z3)
    const errors = vi.spyOn(console, 'error').mockImplementation(() => {})
    injected.attempt = WRONG
    try {
      const { output } = await solve(solver, ['Pr(A) > 1/2', 'Pr(A) < 1/3'])
      expect(output.status).toBe('unsat')
    } finally {
      injected.attempt = undefined
      errors.mockRestore()
    }
  }, 60_000)

  test('the exact check agrees with the reference semantics for undefined terms', () => {
    const check = (inputs: string[], states: [number, number][], regular: boolean = false, variables: Record<string, [number, number]> = {}) => {
      const { constraints, tt } = problem(inputs)
      const value = ([n, d]: [number, number]): ModelAssignmentOutput =>
        n < 0 ? { tag: 'negative', inner: value([-n, d]) }
          : d === 1 ? { tag: 'literal', value: n }
          : { tag: 'rational', numerator: { tag: 'literal', value: n }, denominator: { tag: 'literal', value: d } }
      const assignments: Record<number, ModelAssignmentOutput> = {}
      states.forEach((state, index) => { assignments[index] = value(state) })
      return z3_integration.model_satisfies_constraints(tt, translate(tt, constraints), regular, assignments, (id) => variables[id] === undefined ? undefined : value(variables[id]))
    }
    const tt = problem(['Pr(A) = Pr(B)']).tt
    // State order follows the truth table; find the state where A and B are both true.
    const both = [...tt.state_indices()].find((index) => [...tt.letters()].every((letter) => tt.letter_value_from_index(letter, index)))
    expect(both).toBeDefined()
    const uniform: [number, number][] = [[1, 4], [1, 4], [1, 4], [1, 4]]
    const half: [number, number][] = [[1, 2], [1, 2]]
    expect(check(['Pr(A) = 1/2', 'Pr(A & B) = Pr(A) * Pr(B)'], uniform)).toBe(true)
    expect(check(['Pr(A) = 1/2', 'Pr(A & B) > Pr(A) * Pr(B)'], uniform)).toBe(false)
    expect(check(['Pr(A | B) = 1/2'], uniform, true)).toBe(true)
    // States must be probabilities, positive under Regular, and sum to one.
    expect(check(['Pr(A v B) >= 0'], [[1, 2], [1, 2], [0, 1], [0, 1]], false)).toBe(true)
    expect(check(['Pr(A v B) >= 0'], [[1, 2], [1, 2], [0, 1], [0, 1]], true)).toBe(false)
    expect(check(['Pr(A v B) >= 0'], [[1, 2], [1, 2], [1, 4], [0, 1]])).toBe(false)
    expect(check(['Pr(A v B) >= 0'], [[3, 2], [-1, 2], [0, 1], [0, 1]])).toBe(false)
    // The last state may be left out: it is one minus the others.
    expect(check(['Pr(A) = 1/2', 'Pr(A & B) = Pr(A) * Pr(B)'], uniform.slice(0, 3))).toBe(true)
    expect(check(['Pr(A v B) >= 0'], [[1, 2], [1, 2], [1, 4]])).toBe(false)
    // A comparison with an undefined term is false, and so is its negation.
    const certain: [number, number][] = [[0, 1], [0, 1], [0, 1], [0, 1]]
    certain[both as number] = [1, 1]
    expect(check(['Pr(A | ~B) = 0'], certain)).toBe(false)
    expect(check(['~(Pr(A | ~B) = 0)'], certain)).toBe(false)
    expect(check(['Pr(A) = 1 v Pr(A | ~B) = 0'], certain)).toBe(true)
    expect(check(['Pr(A | ~B) = 0 -> Pr(A) = 0'], certain)).toBe(true)
    expect(check(['(Pr(A | ~B) = 0) <-> (Pr(B | ~A) = 0)'], certain)).toBe(true)
    expect(check(['Pr(A)^2 * x = 1/8'], half, false, { x: [1, 2] })).toBe(true)
    expect(check(['Pr(A)^2 * x = 1/8'], half, false, { x: [1, 3] })).toBe(false)
    expect(check(['Pr(A)^(-2) = 4'], half)).toBe(true)
    expect(check(['Pr(A & ~A)^(-2) = 4'], half)).toBe(false)
    expect(check(['0.25 + Pr(A) = 0.75'], half)).toBe(true)
    // An irrational or missing value cannot be checked this way.
    expect(check(['Pr(A) * x = 1/8'], half)).toBeUndefined()
    const { constraints, tt: tt2 } = problem(['Pr(A)^2 = 1/2'])
    const root: ModelAssignmentOutput = { tag: 'generic-root-obj', index: 2, degree: 2, coefficients: [2, 0, -1] }
    expect(z3_integration.model_satisfies_constraints(tt2, translate(tt2, constraints), false, { 0: root }, () => undefined)).toBeUndefined()
  })

  test('every model the solver returns for ordinary problems passes the check (no false alarms)', async () => {
    const z3 = await real_z3()
    const solver = new WrappedSolver(z3, async () => z3)
    const errors = vi.spyOn(console, 'error').mockImplementation(() => {})
    const cases: [string[], boolean][] = [
      [['Pr(A | B) > Pr(A)', 'Pr(B | A) < Pr(B) + 1/2'], false],
      [['Pr(A | B) > Pr(A)', 'Pr(A | ~B) < Pr(A)', 'Pr(A & B) = 1/7'], true],
      [['Pr(A | B) = 1/2 -> Pr(A) = 2', 'Pr(B) = 0'], false],
      [['~(Pr(A | B) = 1/2)', 'Pr(B) > 0'], false],
      [['Pr(A) * x = 1/3', 'x > 2', 'Pr(A & B) = Pr(A) * Pr(B)', 'Pr(B) = 1/5'], true],
      [['Pr(X | Y & Z) > Pr(X | Z)', 'Pr(X | Y & ~Z) > Pr(X | ~Z)', 'Pr(X | Y) < Pr(X)'], true],
      [['Pr(A | B) > Pr(A)', 'Pr(C | D) > Pr(C)', 'Pr(E | F) > Pr(E)', 'Pr(G | H) > Pr(G)'], true],
      [['Pr(A & B) = Pr(A) * Pr(B)', 'Pr(A & C) = Pr(A) * Pr(C)', 'Pr(B & C) = Pr(B) * Pr(C)', 'Pr(A & B & C) ≠ Pr(A) * Pr(B) * Pr(C)'], false],
      [['Pr(A | B) + Pr(B | C) + Pr(C | A) > 2', 'Pr(A & B & C) < 1/3'], false],
      [['Pr(A)^(-1) = 3', 'Pr(B | A)^2 < 1/4'], true],
    ]
    try {
      for (const [inputs, regular] of cases) {
        const { constraints, tt } = problem(inputs)
        const { output } = await solve(solver, inputs, { regular })
        expect(output.status).toBe('sat')
        if (output.status !== 'sat') continue
        const verdict = z3_integration.model_satisfies_constraints(tt, translate(tt, constraints), regular, output.state_assignments, (id) => output.variable_assignments[id])
        expect(verdict).not.toBe(false)
      }
      expect(errors.mock.calls.filter((call) => String(call[0]).includes('Discarding a model'))).toEqual([])
    } finally {
      errors.mockRestore()
    }
  }, 120_000)
})

describe('solver attempt boundaries', () => {
  test.each([['unsat-only', 'sat'], ['sat-only', 'unsat']] as const)('%s cannot decide %s', async (accept, answer) => {
    const { z3, calls } = fake_z3(undefined, undefined, async input => input === 'short' ? answer : 'unknown')
    const solver = new WrappedSolver(z3, async () => z3)
    const output = await solver.solve('classic', 5000, undefined, undefined,
      [{ smtlib: 'short', strategy: { tactic: 'default' }, ms: 100, accept }])
    expect(calls.timeouts.map(t => t.input)).toEqual(['short', 'classic'])
    expect(output.status).toBe('unknown')
  })

  test('unknown short attempts leave the final input and its lift intact', async () => {
    const { tt, constraints } = problem(['Pr(A) = 1/2', 'Pr(B) = 1/3', 'Pr(C) = 1/5'])
    const { build_solver_plan } = await import('./solver_inputs')
    const plan = build_solver_plan(tt, constraints, true, classic_input(tt, constraints, true))
    const reduced = plan.attempts.find(a => a.lift?.kind === 'reduced')
    if (!reduced) throw new Error('missing reduced input')
    const z3 = await real_z3()
    const solver = new WrappedSolver(z3, real_z3)
    const result = await solver.solve(reduced.smtlib, 10_000, undefined, undefined,
      [{ smtlib: '(assert false)', strategy: { tactic: 'default' }, ms: 100, accept: 'sat-only' }], reduced.lift)
    if (result.status !== 'sat') throw new Error(result.status)
    expect(Object.keys(result.state_assignments)).toHaveLength(8)
    for (const c of constraints) {
      expect(await result.evaluate(tt, { tag: 'constraint', constraint: c })).toMatchObject({ tag: 'bool-result', result: true })
    }
  })

  test('tactics with different options are isolated across attempts', async () => {
    const { z3, calls } = fake_z3(undefined, undefined, async input => input === 'classic' ? 'unsat' : 'unknown')
    const ctx = z3.Context()
    const options: Record<string, unknown>[] = []
    ctx.Tactic = class {
      params = {}
      solver() {
        const s = new ctx.Solver()
        const set = s.set.bind(s)
        s.set = (k: string, v: unknown) => {
          if (k !== 'timeout') Object.assign(this.params, { [k]: v })
          else options.push({ ...this.params })
          set(k, v)
        }
        return s
      }
    }
    z3.Context = () => ctx
    const solver = new WrappedSolver(z3, async () => z3)
    const output = await solver.solve('classic', 5000, undefined, undefined, [
      { smtlib: 'one', strategy: { tactic: 'qfnra-nlsat', params: { variable_ordering_strategy: 1 } }, ms: 100 },
      { smtlib: 'two', strategy: { tactic: 'qfnra-nlsat', params: { reorder: false } }, ms: 100 },
    ])
    expect(options).toEqual([{ variable_ordering_strategy: 1 }, { reorder: false }])
    expect(calls.timeouts.map(t => t.input)).toEqual(['one', 'two', 'classic'])
    expect(output.status).toBe('unsat')
  })

  test('a fatal trap creating a solver retires the engine before the next attempt', async () => {
    const old = fake_z3('sat')
    const fresh = fake_z3('unsat')
    const ctx = old.z3.Context()
    ctx.Solver = class { constructor() { throw new WebAssembly.RuntimeError('memory access out of bounds') } }
    old.z3.Context = () => ctx
    const solver = new WrappedSolver(old.z3, async () => fresh.z3)
    const output = await solver.solve('classic', 5000, undefined, undefined,
      [{ smtlib: 'short', strategy: { tactic: 'default' }, ms: 100 }])
    expect(old.calls.terminated).toBe(1)
    expect(fresh.calls.timeouts.map(t => t.input)).toEqual(['classic'])
    expect(output.status).toBe('unsat')
  })

  test('a failed reload still stops the old workers and cancels their timers', async () => {
    const old = fake_z3(undefined)
    const cleanup = vi.fn(() => expect(old.calls.terminated).toBe(1))
    old.z3.em.async_cancel = cleanup
    const solver = new WrappedSolver(old.z3, async () => undefined)
    const controller = new AbortController()
    const pending = solver.solve('old', 5000, controller.signal)
    await vi.waitFor(() => expect(old.calls.checks).toBe(1))
    controller.abort()
    expect((await pending).status).toBe('cancelled')
    expect(cleanup).toHaveBeenCalledOnce()
    expect((await solver.solve('new', 1000)).status).toBe('exception')
  })
})

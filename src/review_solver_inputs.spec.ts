import { describe, expect, test } from 'vitest'
import { assert_parse_constraint } from './parser'
import { constraints_to_smtlib_lines, eliminate_state_variable_index, enrich_constraints, translate, TruthTable, variables_in_constraints } from './pr_sat'
import { s_to_string } from './s'
import { build_solver_plan, solver_input, type PlannedAttempt, type SolverPlan } from './solver_inputs'
import { init_z3, pr_sat_wrapped, WrappedSolver } from './z3_integration'

// Regressions from the December 2026 code review of the solver plan
// (src/solver_inputs.ts): work that grew without bound before the solve
// started, shortcuts that were lost when a problem was written differently,
// and the choice of the final input.

const LETTERS = 'ABCDEFGHIJKL'.split('')

const parse = (lines: string[], regular = false) => {
  const constraints = lines.map((line) => assert_parse_constraint(line))
  const tt = new TruthTable(variables_in_constraints(constraints))
  const eliminate = tt.n_states() - 1
  const [, eliminated] = eliminate_state_variable_index(tt.n_states(), eliminate, enrich_constraints(tt, eliminate, regular, translate(tt, constraints)))
  const usual = constraints_to_smtlib_lines(tt, eliminate, eliminated).map((line) => s_to_string(line, false)).join('\n')
  return { constraints, tt, usual }
}

const plan_of = (lines: string[], regular = false): { plan: SolverPlan, usual: string, ms: number } => {
  const { constraints, tt, usual } = parse(lines, regular)
  const start = performance.now()
  const plan = build_solver_plan(tt, constraints, regular, usual)
  return { plan, usual, ms: performance.now() - start }
}

const texts = (attempt: PlannedAttempt): string[] => attempt.unsat_branches ?? [attempt.smtlib]
const all_texts = (plan: SolverPlan): string[] => [...plan.attempts.flatMap(texts), plan.fallback_smtlib]
const is_split = (attempt: PlannedAttempt): boolean => attempt.unsat_branches !== undefined

const solve = async (lines: string[], regular: boolean, timeout_ms: number) => {
  const z3 = await init_z3()
  const solver = new WrappedSolver(z3, async () => z3)
  const { constraints, tt } = parse(lines, regular)
  const start = performance.now()
  const { solver_output } = await pr_sat_wrapped(solver, tt, constraints, { regular, timeout_ms })
  if (solver_output.status === 'sat') {
    for (const constraint of constraints) {
      expect(await solver_output.evaluate(tt, { tag: 'constraint', constraint })).toMatchObject({ tag: 'bool-result', result: true })
    }
  }
  return { status: solver_output.status, ms: performance.now() - start }
}

// 1/(1 + 1/(1 + ... Pr(A | B))), `depth` levels deep.
const continued_fraction = (depth: number): string => {
  let term = 'Pr(A | B)'
  for (let i = 0; i < depth; i++) term = `1/(1 + ${term})`
  return term
}
const nested_power = (base: string): string => `((((${base})^8)^8)^8)^8`
// One constraint over every letter, then `lines` relevance comparisons.
const relevance = (letters: number, lines: number): string[] => {
  const ls = LETTERS.slice(0, letters)
  return [
    `Pr(${ls.join(' v ')}) < 1`,
    ...Array.from({ length: lines }, (_, i) => `Pr(${ls[i % letters]} | ${ls[(i + 1) % letters]} & ${ls[(i + 5) % letters]}) > Pr(${ls[i % letters]} | ${ls[(i + 1) % letters]})`),
  ]
}
const average_of_conditionals = (letters: number, terms: number): string =>
  `(${Array.from({ length: terms }, (_, j) => `Pr(${LETTERS[j % letters]} | ${LETTERS[(j + 2) % letters]})`).join(' + ')}) / ${terms} > 1/2`
// All 26 product equalities for five propositions, the last one negated.
const FIVE_WAY_INDEPENDENCE: string[] = (() => {
  const vs = ['X', 'Y', 'Z', 'U', 'V']
  const lines: string[] = []
  for (let mask = 1; mask < 32; mask++) {
    const chosen = vs.filter((_, i) => (mask >> i) & 1)
    if (chosen.length >= 2) lines.push(`Pr(${chosen.join(' & ')}) ${chosen.length === 5 ? '!=' : '='} ${chosen.map((v) => `Pr(${v})`).join(' * ')}`)
  }
  return lines
})()
const COHERENCE_SUM =
  '(Pr(A | B & C) - Pr(A | ~(B & C))) / (Pr(A | B & C) + Pr(A | ~(B & C)))' +
  ' + (Pr(B | A & C) - Pr(B | ~(A & C))) / (Pr(B | A & C) + Pr(B | ~(A & C)))' +
  ' + (Pr(C | A & B) - Pr(C | ~(A & B))) / (Pr(C | A & B) + Pr(C | ~(A & B)))'
const coherence = (bound: string): string[] => [
  'Pr(A & B & C) <= Pr(A) * Pr(B) * Pr(C)', `${COHERENCE_SUM} > ${bound}`, 'Pr(A | B) > Pr(A)', 'Pr(B | C) > Pr(B)', 'Pr(C | A) > Pr(C)',
]
// A sum of conditional probabilities along a chain of letters, and one constraint over all of them.
const chain_sum = (letters: number, bound: string): string[] => [
  `Pr(${LETTERS.slice(0, letters).join(' & ')}) > 1/10000`,
  `${Array.from({ length: letters - 1 }, (_, i) => `Pr(${LETTERS[i]} | ${LETTERS[i + 1]})`).join(' + ')} > ${bound}`,
]

describe('clearing fractions is bounded', () => {
  test('a deeply nested fraction does not grow the solver inputs', async () => {
    // Each level multiplied the cleared text by about 1.6: 65 MB at 30 levels,
    // which stopped Z3 for every later solve.
    const lines = [`${continued_fraction(30)} > 3/5`]
    const { plan, usual } = plan_of(lines)
    expect(plan.instant_unsat).toBe(false)
    expect(plan.fallback_smtlib).toBe(usual)
    expect(Math.max(...all_texts(plan).map((text) => text.length))).toBeLessThan(1_000_000)
    expect((await solve(lines, false, 20_000)).status).toBe('sat')
    expect((await solve([...lines, `${continued_fraction(30)} < 3/5`], false, 20_000)).status).toBe('unsat')
  }, 60_000)

  test('nested powers of conditional probabilities are planned at once', () => {
    // 4096 copies of each denominator were compared pairwise as text (7.7 s).
    const { plan, usual, ms } = plan_of([`${nested_power('Pr(A | B)')} > ${nested_power('Pr(B | A)')}`])
    expect(ms).toBeLessThan(2000)
    expect(plan.fallback_smtlib).toBe(usual)
    const sum = plan_of([`${nested_power('Pr(A | B)')} + ${nested_power('Pr(A | C)')} > 1`])
    expect(sum.ms).toBeLessThan(2000)
  })

  test('a sum of many ratios is not multiplied out into one product', () => {
    // Seven denominators over 8 letters: Z3 ran out of memory multiplying them.
    const { plan } = plan_of(chain_sum(8, '4'))
    for (const text of all_texts(plan)) {
      const widest = text.split('\n').reduce((most, line) => Math.max(most, (line.match(/\(\* /g) ?? []).length), 0)
      expect(widest).toBeLessThan(7)
    }
  })

  test('small problems are cleared as before', () => {
    const { plan } = plan_of(['Pr(A | B) > Pr(A)', 'Pr(C | D) >= 1/2 * Pr(C)'])
    const reduced = plan.attempts.find((attempt) => attempt.lift?.kind === 'reduced' && attempt.strategy.tactic === 'default')
    expect(reduced).toBeDefined()
    expect(reduced!.smtlib).not.toContain('(/ ')
  })
})

describe('planning a large problem does not hold the page', () => {
  test('conditional constraints over a 12-letter table', () => {
    // 2.1 s and 4.2 s before (the usual input takes about 30 ms to write).
    expect(plan_of(relevance(12, 12)).ms).toBeLessThan(1000)
    expect(plan_of(relevance(12, 24)).ms).toBeLessThan(1000)
    expect(plan_of(relevance(12, 12), true).ms).toBeLessThan(1000)
  })

  test('a sum of conditionals on a large table is not split branch by branch', () => {
    // Every branch was reduced on its own before the solve started: 3 s at 10
    // letters, 11 s at 11, over a minute at 12.
    const big = plan_of([...relevance(11, 12), average_of_conditionals(11, 16)])
    expect(big.ms).toBeLessThan(1500)
    expect(big.plan.attempts.some(is_split)).toBe(false)
    // The split is still made where it is cheap.
    expect(plan_of(coherence('0'), true).plan.attempts.filter(is_split).length).toBe(2)
  })

  test('no short attempt has an input that takes as long to read as it may run', () => {
    // Two 200 ms attempts each re-read 0.9 MB of the usual input.
    for (const regular of [false, true]) {
      const { plan } = plan_of(relevance(12, 12), regular)
      for (const attempt of plan.attempts) {
        if (attempt.remaining_share !== undefined || attempt.full_budget) continue
        expect(texts(attempt).reduce((total, text) => total + text.length, 0)).toBeLessThanOrEqual(attempt.ms * 1000)
      }
    }
  })

  test('the reduction does not depend on how much stack is left', () => {
    // Sums over a 12-letter clique were chains 4095 levels deep and every pass
    // recursed along them. With a quarter of the stack in use the reduction
    // ran out of stack and was dropped, and with it the linear input.
    const ls = LETTERS
    const { constraints, tt, usual } = parse([`Pr(${ls.join(' & ')}) > 0`, ...ls.map((l, i) => `Pr(${l}) <= ${i + 2}/40`), `Pr(${ls.join(' v ')}) >= 4/5`])
    const dive = <T>(levels: number, then: () => T): T => levels === 0 ? then() : dive(levels - 1, then)
    // The largest power of two of such calls that fits: between a half and all of the stack.
    let fits = 256
    for (;;) {
      try { dive(fits * 2, () => 0) } catch { break }
      fits *= 2
    }
    const plan = dive(fits / 2, () => build_solver_plan(tt, constraints, false, usual))
    expect(plan.attempts.length).toBe(1)
    expect(plan.attempts[0].strategy).toEqual({ tactic: 'qflra' })
  })
})

describe('a problem keeps its shortcuts when it is written differently', () => {
  test('a six-letter Regular chain keeps the short whole-table term attempt', async () => {
    const lines = chain_sum(6, '3')
    const { tt, constraints } = parse(lines, true)
    const full = solver_input(tt, constraints, true, 'terms')
    expect(full).toBeDefined()
    const { plan } = plan_of(lines, true)
    expect(plan.attempts.some(a => a.smtlib === full && a.lift === undefined &&
      a.strategy.tactic === 'qfnra-nlsat' && a.strategy.params?.reorder === false)).toBe(true)
    expect((await solve(lines, true, 20_000)).status).toBe('sat')
  })

  test('crossing the Regular boundary allows only one direction of inference', () => {
    const lines = ['Pr(C | A) > Pr(C)', 'Pr(B | A) > Pr(B)', 'Pr(B v C | A) <= Pr(B v C)', 'Pr(A & B)^2 = Pr(C)^3']
    const { tt, constraints, usual } = parse(lines)
    const strict = solver_input(tt, constraints, true, 'terms')
    expect(strict).toBeDefined()
    for (const [regular, input, accept] of [[true, usual, 'unsat-only'], [false, strict, 'sat-only']] as const) {
      const matches = plan_of(lines, regular).plan.attempts.filter(a => a.smtlib === input)
      expect(matches.length).toBeGreaterThan(0)
      for (const attempt of matches) expect(attempt.accept).toBe(accept)
    }
  })

  test('an unrelated letter does not lose the term-coordinate attempts', async () => {
    // Five-way independence was answered in about a second by a
    // term-coordinate attempt; with `Pr(A) > 0` added it timed out, and past
    // 64 states there was no such attempt at all.
    for (const extra of [['Pr(A) > 0'], ['Pr(A) > 0', 'Pr(B) < 1/2', 'Pr(C | D) = 1/3']]) {
      const { plan } = plan_of([...FIVE_WAY_INDEPENDENCE, ...extra])
      const on_terms = plan.attempts.filter((attempt) => attempt.lift?.kind === 'reduced' && /\(declare-const t_\d+_\d+ Real\)/.test(attempt.smtlib))
      expect(on_terms.length).toBeGreaterThanOrEqual(5)
      expect(on_terms.some((attempt) => attempt.accept === 'sat-only')).toBe(true)
    }
    expect((await solve([...FIVE_WAY_INDEPENDENCE, 'Pr(A) > 0'], false, 30_000)).status).toBe('sat')
    expect((await solve([...FIVE_WAY_INDEPENDENCE, 'Pr(A) > 0', 'Pr(B) < 1/2', 'Pr(C | D) = 1/3'], false, 30_000)).status).toBe('sat')
  }, 120_000)

  test('term coordinates on the reduced problem give the right verdicts and models', async () => {
    const cases: [string[], boolean, 'sat' | 'unsat'][] = [
      [['Pr(X | Y) > Pr(X)', 'Pr(Y | X) < Pr(Y)', 'Pr(A) > 0'], false, 'unsat'],
      [['Pr(X | Y & Z) > Pr(X | Z)', 'Pr(X | Y & ~Z) > Pr(X | ~Z)', 'Pr(X | Y) < Pr(X)', 'Pr(A | B) = 1/3'], true, 'sat'],
      [['Pr(X | Y & Z) > Pr(X)', 'Pr(X | Y & ~Z) > Pr(X)', 'Pr(X | Y) < Pr(X)', 'Pr(A) = Pr(B)^2'], false, 'unsat'],
      [['Pr(X v Y) * Pr(X & Y) = 1/8', 'Pr(Y | X) = 1', 'Pr(A | B) > Pr(A)', 'Pr(A) * w = 1', 'w < 3'], false, 'sat'],
      [['Pr(X & Y) * Pr(Y v Z) > Pr(X v Y) * Pr(Y & Z)', 'Pr(X) = Pr(Z)', 'Pr(A & B) = 0', 'Pr(A v B) = 1', 'Pr(A) * Pr(B) = 1/5'], false, 'sat'],
    ]
    const z3 = await init_z3()
    const solver = new WrappedSolver(z3, async () => z3)
    for (const [lines, regular, expected] of cases) {
      const { constraints, tt } = parse(lines, regular)
      const plan = build_solver_plan(tt, constraints, regular, '')
      const on_terms = plan.attempts.filter((attempt) => attempt.lift?.kind === 'reduced' && attempt.smtlib.includes('(declare-const t_'))
      expect(on_terms.length, lines.join(' ; ')).toBeGreaterThan(0)
      for (const attempt of on_terms) {
        // Each such input on its own, with its own way back to the truth table.
        const output = await solver.solve(attempt.smtlib, 20_000, undefined, undefined, [], attempt.lift)
        if (attempt.accept === 'sat-only' && output.status !== 'sat') continue
        expect(output.status, lines.join(' ; ')).toBe(expected)
        if (output.status !== 'sat') continue
        for (const constraint of constraints) {
          expect(await output.evaluate(tt, { tag: 'constraint', constraint }), lines.join(' ; ')).toMatchObject({ tag: 'bool-result', result: true })
        }
        for (const i of tt.state_indices()) expect(output.state_assignments[i]).toBeDefined()
      }
    }
  }, 120_000)

  test('a bound written as an ordinary decimal is a constant for the sum-sign split', async () => {
    // 0.5 has no source text (its double prints back as typed) and was not
    // read as a constant: no split, and no answer within the limit.
    for (const bound of ['1/2', '0.50', '0.5', '0.25', '1.5']) {
      expect(plan_of(['Pr(A | B) + Pr(C | A) > ' + bound], true).plan.attempts.filter(is_split).length, bound).toBe(2)
    }
    expect((await solve(coherence('0.5'), true, 60_000)).status).toBe('unsat')
    expect((await solve(coherence('0.25'), true, 60_000)).status).toBe('unsat')
  }, 60_000)
})

describe('the usual input always has the last word', () => {
  test('the fallback is the usual input in every plan', () => {
    const problems: [string[], boolean][] = [
      [['Pr(A | B) >= 1/2', 'Pr(A) <= 1/3'], false],                      // linear
      [['Pr(A & B) = Pr(A) * Pr(B)', 'Pr(C | D) > Pr(C)'], false],        // two groups of letters
      [['Pr(A | B) > Pr(A)', 'Pr(C | B) > Pr(C)'], true],                 // shared letter
      [['Pr(A | B) > Pr(A)', 'Pr(B | A) < Pr(B)'], false],                // no reduction
      [chain_sum(8, '4'), false],
    ]
    for (const [lines, regular] of problems) {
      const { plan, usual } = plan_of(lines, regular)
      expect(plan.fallback_smtlib, lines.join(' ; ')).toBe(usual)
      expect(plan.fallback_lift).toEqual({ kind: 'direct' })
    }
  })

  test('a reduced input shares the remaining time with the usual input', () => {
    const { plan, usual } = plan_of(['Pr(A & B) = Pr(A) * Pr(B)', 'Pr(C | D) > Pr(C)'])
    const last = plan.attempts[plan.attempts.length - 1]
    expect(last.lift?.kind).toBe('reduced')
    expect(last.remaining_share).toBe(0.5)
    expect(last.strategy).toEqual({ tactic: 'default' })
    // The usual input also has a turn of its own among the short attempts.
    expect(plan.attempts.some((attempt) => attempt.smtlib === usual && attempt.strategy.tactic === 'default')).toBe(true)
  })

  test('a problem the usual input answers in seconds is answered', async () => {
    // The reduced input was the only long attempt; Z3 ran out of memory on it
    // and the page never answered. The usual input says SAT in about 2 s.
    const { status } = await solve(chain_sum(8, '4'), false, 60_000)
    expect(status).toBe('sat')
  }, 90_000)
})

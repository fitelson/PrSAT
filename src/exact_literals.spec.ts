import { describe, expect, test } from 'vitest'
import { assert_parse_constraint } from './parser'
import { TruthTable, variables_in_constraints } from './pr_sat'
import { init_z3, pr_sat_wrapped, WrappedSolver } from './z3_integration'

// A literal's double can be rounded: 0.99999999999999999 (17 nines) has the
// value 1, and a number with 330 zeros after the point has the value 0. The
// solver shortcuts must go by the digits as typed, as the classic input does.
// (December 2026 code review: each of these gave the wrong verdict.)

const TINY = `0.${'0'.repeat(330)}1`
const NINES = '0.99999999999999999'
const ONE_PLUS = '1.00000000000000000001'

const CASES: [string[], boolean, 'sat' | 'unsat'][] = [
  [[`Pr(A) = ${NINES}`], false, 'sat'],
  [[`Pr(A) >= ${NINES}`, 'Pr(A) < 1'], false, 'sat'],
  [[`${NINES} = Pr(A)`, 'Pr(~A) > 0'], false, 'sat'],
  [[`Pr(A | B) = ${NINES}`, 'Pr(~A & B) > 0'], false, 'sat'],
  [[`Pr(A) * ${ONE_PLUS} = Pr(A)`, 'Pr(A) > 0'], false, 'unsat'],
  [[`Pr(A) / ${ONE_PLUS} = Pr(A)`, 'Pr(A) > 0'], false, 'unsat'],
  [[`Pr(A) - ${TINY} = Pr(A)`], false, 'unsat'],
  [[`Pr(A) + ${TINY} = Pr(A)`], true, 'unsat'],
  [[`Pr(A) = ${TINY}`], false, 'sat'],
  [[`Pr(A) <= ${TINY}`, 'Pr(A) > 0'], false, 'sat'],
  [[`Pr(A & B)^2 < ${TINY}`], true, 'sat'],
  [['Pr(A & B) > 0', `Pr(A & B) * Pr(A) = ${TINY}`], false, 'sat'],
  [['Pr(B | K) > 1/2', `Pr(K) < ${TINY}`], false, 'sat'],
  [[`Pr(A | B) + Pr(B | A) >= ${NINES} * 2`, 'Pr(A & B) < Pr(A)', 'Pr(A & B) < Pr(B)'], false, 'sat'],
  // Further shapes from the reviewers' reports, one for each shortcut.
  [[`Pr(H | E) >= ${NINES}`, 'Pr(H) < 1/2'], true, 'sat'],
  [['Pr(A | B) * 1.00000000000000001 = Pr(A | C)', 'Pr(A | B) = Pr(A | C)'], true, 'unsat'],
  [[`Pr(A | B) + Pr(A | C) >= ${NINES} * 2`], true, 'sat'],
  [[`(Pr(A | B) + Pr(B | A)) / ${NINES} >= 2`], true, 'sat'],
  [['Pr(A | B) = 1/2', `Pr(A & B) < ${TINY}`], false, 'sat'],
  [[`Pr(A | B) > Pr(A) + ${TINY}`, `Pr(C | B) = ${TINY}`], false, 'sat'],
  [['Pr(A)^2 * 1.00000000000000001 = Pr(A)^2', 'Pr(A) > 0'], false, 'unsat'],
  [[`x * ${NINES} = x`, 'x > 0', 'Pr(A) > 0'], false, 'unsat'],
  [[`Pr(A) / ${TINY} = 1`], false, 'sat'],
  [[`Pr(A) = ${NINES}`, 'Pr(A) = 1'], false, 'unsat'],
  // A literal that IS 0 or 1, however it is written, still counts as 0 or 1.
  [['Pr(A) = 1.0'], false, 'sat'],
  [['Pr(A) = 1.0'], true, 'unsat'],
  [['Pr(A) = 0.0'], true, 'unsat'],
]

describe('literals are compared by their exact digits', () => {
  test('numbers that round to 0 or 1 are not treated as 0 or 1', async () => {
    const z3 = await init_z3()
    const solver = new WrappedSolver(z3, async () => z3)
    for (const [lines, regular, expected] of CASES) {
      const constraints = lines.map((l) => assert_parse_constraint(l))
      const tt = new TruthTable(variables_in_constraints(constraints))
      const { solver_output } = await pr_sat_wrapped(solver, tt, constraints, { regular, timeout_ms: 20_000 })
      expect(solver_output.status, `${regular ? 'Regular' : 'non-Regular'}: ${lines.join(' ; ').slice(0, 80)}`).toBe(expected)
      if (solver_output.status === 'sat') {
        for (const constraint of constraints) {
          const value = await solver_output.evaluate(tt, { tag: 'constraint', constraint })
          expect(value, lines.join(' ; ').slice(0, 80)).toMatchObject({ tag: 'bool-result', result: true })
        }
      }
    }
  }, 240_000)
})

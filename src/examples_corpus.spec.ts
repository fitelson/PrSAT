import { readFileSync } from 'node:fs'
import { beforeAll, expect, test } from 'vitest'
import { assert_parse_constraint } from './parser'
import { TruthTable, variables_in_constraints } from './pr_sat'
import { init_z3, pr_sat_wrapped, WrappedSolver } from './z3_integration'

// The 51 published examples in the 5 December 2026 benchmark, each in
// both modes. Pin line ranges so a broken parse cannot silently drop a case.
// [first line, line count, non-Regular verdict, Regular verdict]
const examples = [
  [16, 1, 'unsat', 'unsat'],
  [19, 1, 'unsat', 'unsat'],
  [21, 1, 'unsat', 'unsat'],
  [23, 1, 'unsat', 'unsat'],
  [28, 3, 'sat', 'sat'],
  [33, 2, 'sat', 'sat'],
  [37, 3, 'unsat', 'unsat'],
  [48, 1, 'unsat', 'unsat'],
  [51, 3, 'unsat', 'unsat'],
  [56, 3, 'unsat', 'unsat'],
  [61, 3, 'unsat', 'unsat'],
  [66, 3, 'unsat', 'unsat'],
  [71, 3, 'sat', 'sat'],
  [76, 3, 'sat', 'sat'],
  [81, 3, 'sat', 'sat'],
  [86, 4, 'unsat', 'unsat'],
  [92, 5, 'unsat', 'unsat'],
  [99, 3, 'sat', 'sat'],
  [104, 5, 'unsat', 'unsat'],
  [113, 4, 'sat', 'sat'],
  [119, 1, 'sat', 'sat'],
  [123, 11, 'sat', 'sat'],
  [136, 1, 'sat', 'sat'],
  [139, 1, 'sat', 'sat'],
  [142, 4, 'unsat', 'unsat'],
  [149, 5, 'sat', 'unsat'],
  [156, 11, 'unsat', 'unsat'],
  [169, 11, 'sat', 'unsat'],
  [183, 11, 'unsat', 'unsat'],
  [197, 13, 'sat', 'unsat'],
  [214, 14, 'unsat', 'unsat'],
  [290, 15, 'sat', 'unsat'],
  [308, 14, 'unsat', 'unsat'],
  [368, 14, 'sat', 'unsat'],
  [431, 13, 'unsat', 'unsat'],
  [446, 4, 'unsat', 'unsat'],
  [452, 4, 'unsat', 'unsat'],
  [459, 4, 'sat', 'unsat'],
  [465, 4, 'unsat', 'unsat'],
  [473, 4, 'unsat', 'unsat'],
  [481, 4, 'unsat', 'unsat'],
  [489, 4, 'sat', 'unsat'],
  [495, 4, 'unsat', 'unsat'],
  [503, 38, 'sat', 'sat'],
  [544, 2, 'sat', 'sat'],
  [638, 3, 'sat', 'sat'],
  [690, 5, 'sat', 'sat'],
  [746, 2, 'sat', 'sat'],
  [795, 5, 'sat', 'sat'],
  [850, 3, 'sat', 'sat'],
  [856, 3, 'unsat', 'unsat'],
] as const
const source = readFileSync(new URL('../probability_table_generator_inputs.txt', import.meta.url), 'utf8').split(/\r?\n/)
let solver: WrappedSolver
beforeAll(async () => { solver = new WrappedSolver(await init_z3(), init_z3) })

for (const [line, count, normal, strict] of examples) {
  const constraints = source.slice(line - 1, line - 1 + count).map(s => assert_parse_constraint(s.trim()))
  const tt = new TruthTable(variables_in_constraints(constraints))
  for (const regular of [false, true]) {
    test(`line ${line}, Regular ${regular}`, async () => {
      const { solver_output } = await pr_sat_wrapped(solver, tt, constraints, { regular })
      expect(solver_output.status).toBe(regular ? strict : normal)
    })
  }
}

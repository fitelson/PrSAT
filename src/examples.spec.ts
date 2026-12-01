import { readdirSync, readFileSync } from 'node:fs'
import { describe, expect, test } from 'vitest'

import { assert_parse_constraint, parse_constraint } from './parser'
import { LETKTruthTable } from './letk'
import { letk_sat_wrapped } from './letk_sat'
import { variables_in_constraints } from './pr_sat'
import { init_z3, WrappedSolver } from './z3_integration'

const example_text = readFileSync(new URL('../public/TwistPrSAT_examples.txt', import.meta.url), 'utf8')
const example_constraints = example_text
  .split(/\r?\n/)
  .map((line) => line.trim())
  .filter((line) => line.length > 0)
  .map(assert_parse_constraint)

// Every line of a public example file that states a constraint.
const constraint_lines = (path: string): string[] =>
  readFileSync(new URL(path, import.meta.url), 'utf8')
    .split(/\r?\n/)
    .map((line) => line.trim())
    .filter((line) => line.startsWith('Pr(') && /[=<>≠≤≥]/.test(line))

describe('public example files and the lower-case variable rule', () => {
  // Real variables are lower-case words, and so are the connective words
  // `o`, `cnot` and `v`. Every published example must still parse, and none
  // of its connectives may be read as a variable.
  test.each([
    ['../public/TwistPrSAT_examples.txt', 13],
    ['../public/TwistPrSAT_all_examples.txt', 27],
    // The index states thirteen challenges in full; it describes number 08 in prose.
    ['../public/TwistPrSAT_theorem_examples.txt', 13],
  ])('%s parses with no real variables', (path, expected_count) => {
    const lines = constraint_lines(path)
    expect(lines).toHaveLength(expected_count)
    for (const line of lines) {
      const parsed = parse_constraint(line)
      expect(parsed[0], line).toBe(true)
      if (!parsed[0]) continue
      expect(variables_in_constraints([parsed[1]]).real, line).toEqual([])
    }
  })

  test('the master file repeats the ready-to-load files exactly', () => {
    const theorem_files = readdirSync(new URL('../public/theorems/', import.meta.url)).filter((name) => name.endsWith('.txt')).sort()
    expect(theorem_files).toHaveLength(14)
    const separate = [
      ...constraint_lines('../public/TwistPrSAT_examples.txt'),
      ...theorem_files.flatMap((name) => constraint_lines(`../public/theorems/${name}`)),
    ]
    expect(constraint_lines('../public/TwistPrSAT_all_examples.txt')).toEqual(separate)
  })
})

describe('public TwistPrSAT example file', () => {
  test('contains thirteen parseable constraints over one letter', () => {
    expect(example_constraints).toHaveLength(13)
    const table = new LETKTruthTable(variables_in_constraints(example_constraints))
    expect(table.n_letters()).toBe(1)
    expect(table.n_states()).toBe(6)
  })

  test('is satisfiable through Z3', async () => {
    const table = new LETKTruthTable(variables_in_constraints(example_constraints))
    const z3 = await init_z3()
    if (z3 === undefined) throw new Error('Z3 failed to initialize')
    const result = await letk_sat_wrapped(new WrappedSolver(z3, init_z3), table, example_constraints)
    expect(result.solver_output.status).toBe('sat')
  })
})

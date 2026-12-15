import { expect, test } from 'vitest'
import { bounded_evaluation } from './model_bounds'
import { parse_constraint_or_real_expr } from './parser'
import { TruthTable, variables_in_constraints } from './pr_sat'
import { assert_result } from './utils'
import type { ModelAssignmentOutput } from './z3_integration'

const tt = new TruthTable(variables_in_constraints([]))
const x: ModelAssignmentOutput = { tag: 'generic-root-obj', degree: 2, index: 2, coefficients: [2,0,-1] }
const evaluate = (s: string) => bounded_evaluation(tt, assert_result(parse_constraint_or_real_expr(s)), {}, {x})

test('verified rounding uses signed bounds, never the displayed digits', () => {
  for (const [s, value] of [
    ['x', Math.SQRT1_2], ['1/(x-1)', 1/(Math.SQRT1_2-1)], ['x^(-3)', Math.SQRT1_2**-3],
    ['(x-0.7071)*100000', (Math.SQRT1_2-0.7071)*100000], ['(-x)^2', 0.5],
  ] as const) expect(evaluate(s), s).toEqual({tag: 'approximation', decimal: value.toFixed(4)})
  expect(evaluate('x > 0.7071 & x < 0.7072')).toEqual({ tag: 'bool-result', result: true })
  expect(evaluate('x = 0.7071')).toEqual({ tag: 'bool-result', result: false })
  expect(evaluate('(-1)/x > 0')).toEqual({ tag: 'bool-result', result: false })
})

test('unresolved zeros, rounding boundaries, undefined terms and overlapping intervals are inconclusive', () => {
  for (const input of ['x^2 = 1/2', '~(x^2 = 1/2)', '1/(x^2-1/2)', '1/(x-x)', '0.00005 + x - x',
    '1/0 = 1', '1 = 1 v 1/0 = 1', 'x = x', '0^(-1)']) {
    expect(evaluate(input), input).toBeUndefined()
  }
})

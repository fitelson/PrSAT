// Regression tests for the language findings of the 2026-12-15 code review:
// exponents, sentence-letter subscripts, letter order, edge whitespace and
// the too-long/too-deep guard.
import { describe, expect, test, vi } from 'vitest'
import { assert_parse_constraint, assert_parse_sentence, parse_constraint, parse_constraint_or_real_expr, parse_real_expr } from './parser'
import { checked_integer_exponent, real_expr_builder, real_expr_to_smtlib, signed_integer_literal_value, TruthTable, variables_in_constraints } from './pr_sat'
import { PrSat } from './types'

type RealExpr = PrSat['RealExpr']

const { lit, neg, vbl } = real_expr_builder

describe('exponents are integer literals as typed', () => {
  // parseFloat rounds each of these to an integer double.
  const rounded_to_integer = [
    'x^2.0000000000000000001 = 4',
    'x^1.99999999999999999 = 4',
    'x^0.99999999999999999999 = 3',
    'Pr(A)^0.99999999999999999 = 1/2',
    'Pr(A)^1.00000000000000001 = 1/2',
    `x^0.${'0'.repeat(330)}1 = 1`,
    'x^(-2.0000000000000000001) = 4',
  ]
  test.each(rounded_to_integer)('%s is a syntax error', (input) => {
    expect(parse_constraint(input)[0]).toBe(false)
    expect(parse_constraint_or_real_expr(input)[0]).toBe(false)
  })
  test('a non-integer exponent gets the same message whether or not its double is an integer', () => {
    for (const input of ['x^2.5', 'x^2.0000000000000000001']) {
      const parsed = parse_real_expr(input)
      expect(parsed[0], input).toBe(false)
      expect(parsed[1], input).toContain('exponent must be an integer literal')
    }
  })
  test('exact integer exponents still parse, with or without a zero fraction', () => {
    for (const input of ['x^2 = 4', 'x^2.0 = 4', 'x^2.000 = 4', 'x^002 = 4', 'x^(-2) = 4', 'x^(-2.0) = 4', 'x^0 = 1', 'x^1024 = 0']) {
      expect(parse_constraint(input)[0], input).toBe(true)
    }
  })
  test('signed_integer_literal_value reads the digits as typed, not the rounded double', () => {
    expect(signed_integer_literal_value(lit(2))).toBe(2)
    expect(signed_integer_literal_value(lit(2, '2.0'))).toBe(2)
    expect(signed_integer_literal_value(neg(lit(3)))).toBe(-3)
    expect(signed_integer_literal_value(lit(2, '2.0000000000000000001'))).toBeUndefined()
    expect(signed_integer_literal_value(lit(1, '0.99999999999999999'))).toBeUndefined()
    expect(signed_integer_literal_value(neg(lit(1, '0.99999999999999999')))).toBeUndefined()
    expect(signed_integer_literal_value(lit(2.5))).toBeUndefined()
    expect(signed_integer_literal_value(lit(9007199254740992, '9007199254740993'))).toBeUndefined()
  })
  test('the solver translation refuses a rounded exponent that did not come through the parser', () => {
    expect(() => checked_integer_exponent(vbl('x'), lit(2, '2.0000000000000000001')))
      .toThrow('Exponentiation requires an integer literal exponent.')
  })
})

describe('exponent limits are checked when the line is parsed', () => {
  test.each(['x^1025 = 1', 'x^(-1025) = 1', 'x^2000 = 1', 'x^1000000 = 1', 'Pr(A)^1025 = 1'])('%s is a syntax error', (input) => {
    const parsed = parse_constraint(input)
    expect(parsed[0]).toBe(false)
    expect(parsed[1]).toContain('exponent must be between -1024 and 1024')
  })
  test('the same limit applies to an expression typed in the evaluator', () => {
    const parsed = parse_constraint_or_real_expr('Pr(A)^1025')
    expect(parsed[0]).toBe(false)
    expect(parsed[1]).toContain('exponent must be between -1024 and 1024')
  })
  test('the largest documented exponents still parse', () => {
    for (const input of ['x^1024 = 0', 'x^(-1024) = 1', 'Pr(A)^1024 >= 0']) {
      expect(parse_constraint(input)[0], input).toBe(true)
    }
  })
  test('nested powers that multiply past the expansion limit are a syntax error', () => {
    const parsed = parse_constraint('(x^100)^1000 = 1')
    expect(parsed[0]).toBe(false)
    expect(parsed[1]).toContain('nested exponents multiply')
    // 256 * 256 = 65536 is exactly the limit.
    expect(parse_constraint('(x^256)^256 = 1')[0]).toBe(true)
    expect(parse_constraint('(x^257)^256 = 1')[0]).toBe(false)
    expect(parse_constraint('((x^8)^8)^8 = 1')[0]).toBe(true)
  })
  test('whatever parses passes the letter-independent solver checks', () => {
    for (const input of ['x^1024 = 0', '(x^256)^256 = 1', '(x + y)^1024 = 1']) {
      const constraint = assert_parse_constraint(input)
      const left = constraint.tag === 'equal' ? constraint.left : undefined
      if (left?.tag !== 'power') throw new Error('unexpected shape')
      expect(() => checked_integer_exponent(left.base, left.exponent), input).not.toThrow()
    }
  })
})

describe('the expansion limit that depends on the number of sentence letters', () => {
  const twelve_letter_sum: RealExpr = { tag: 'state_variable_sum', indices: Array.from({ length: 2048 }, (_, i) => i) }
  test('says what the limit is instead of blaming nesting when nothing is nested', () => {
    const attempt = () => real_expr_to_smtlib({ tag: 'power', base: twelve_letter_sum, exponent: lit(33) })
    expect(attempt).toThrow('exponent 33 over a base of 2048 terms gives more than 65536 terms')
    expect(attempt).toThrow('fewer sentence letters')
    expect(attempt).not.toThrow('Nested')
    expect(() => real_expr_to_smtlib({ tag: 'power', base: twelve_letter_sum, exponent: lit(32) })).not.toThrow()
  })
  test('still names nesting when powers are nested', () => {
    const inner: RealExpr = { tag: 'power', base: twelve_letter_sum, exponent: lit(8) }
    expect(() => real_expr_to_smtlib({ tag: 'power', base: inner, exponent: lit(8) })).toThrow('Nested exponents multiply')
  })
})

describe('sentence-letter subscripts', () => {
  test('subscripts too large to tell apart are a syntax error, not one letter', () => {
    // 2^53 and 2^53 + 1 are the same double.
    for (const input of [
      'Pr(A9007199254740993) != Pr(A9007199254740992)',
      'Pr(A9007199254740993 & ~A9007199254740992) > 0',
      'Pr(A9007199254740992) > 0',
      'Pr(A123456789012345678901234567890) > 0',
    ]) {
      const parsed = parse_constraint(input)
      expect(parsed[0], input).toBe(false)
      expect(parsed[1], input).toContain('sentence-letter subscript')
    }
  })
  test('distinct subscripts below the limit stay distinct letters', () => {
    const tt = (input: string) => new TruthTable(variables_in_constraints([assert_parse_constraint(input)]))
    expect(tt('Pr(A3 & ~A2) > 0').n_letters()).toBe(2)
    expect(tt('Pr(A9007199254740991 & ~A9007199254740990) > 0').n_letters()).toBe(2)
    expect(tt('Pr(A & ~A1) > 0').n_letters()).toBe(2)
    expect(tt('Pr(A7 & ~A7) > 0').n_letters()).toBe(1)
  })
})

describe('truth-table letter order', () => {
  const letter_order = (input: string): string[] => {
    const tt = new TruthTable(variables_in_constraints([assert_parse_constraint(input)]))
    return [...tt.letters()].map((l) => `${l.id}${l.index > 0 ? l.index : ''}`)
  }
  // Stands in for a browser whose language has its own alphabet: in Lithuanian
  // Y sorts before J, and in Estonian Z sorts before T.
  const with_browser_language = <T>(locale: string, body: () => T): T => {
    const collator = new Intl.Collator(locale)
    const spy = vi.spyOn(String.prototype, 'localeCompare').mockImplementation(function (this: string, that: string) {
      return collator.compare(String(this), that)
    })
    try {
      return body()
    } finally {
      spy.mockRestore()
    }
  }
  test('the stand-in really reorders the alphabet', () => {
    expect(new Intl.Collator('lt').compare('J', 'Y')).toBeGreaterThan(0)
    expect(new Intl.Collator('et').compare('T', 'Z')).toBeGreaterThan(0)
  })
  test('is A to Z whatever the browser language', () => {
    expect(with_browser_language('lt', () => letter_order('Pr(Y & J) = 1/2'))).toEqual(['J', 'Y'])
    expect(with_browser_language('et', () => letter_order('Pr(Z & T) = 1/2'))).toEqual(['T', 'Z'])
    const all = 'ZYXWVUTSRQPO'.split('')
    expect(with_browser_language('lt', () => letter_order(`Pr(${all.join(' & ')}) = 1/2`))).toEqual([...all].reverse())
  })
  test('the state numbering follows that order', () => {
    // With columns J, Y the second row is J & ~Y.
    const dnf = with_browser_language('lt', () => {
      const constraint = assert_parse_constraint('Pr(J & ~Y) = 1/2')
      const tt = new TruthTable(variables_in_constraints([constraint]))
      return tt.compute_dnf(assert_parse_sentence('J & ~Y'))
    })
    expect(dnf).toEqual([1])
  })
  test('subscripts order numerically within a letter', () => {
    expect(letter_order('Pr(B & A10 & A2 & A & A1) = 1/2')).toEqual(['A', 'A1', 'A2', 'A10', 'B'])
  })
})

describe('whitespace at the edges of a line never matters', () => {
  const cases = [
    '(Pr(A) = 1/2 & Pr(B) = 1/2)',
    '(x = 1)',
    '~(Pr(A) = Pr(B))',
    '-(Pr(A) = 1)',
    '(x = 1) -> (y = 1)',
    '~~(x = 1) <-> ((y = 1) v (z = 2))',
    'x = 1 & y = 1',
    'Pr(A | B) > Pr(A)',
  ]
  const edges: [string, string][] = [[' ', ''], ['', ' '], ['  ', '  '], ['\t', ''], ['', '\t'], [' ', ' '], ['', ' \n']]
  test.each(cases)('%s', (input) => {
    const expected = assert_parse_constraint(input)
    for (const [before, after] of edges) {
      const padded = `${before}${input}${after}`
      expect(parse_constraint(padded), JSON.stringify(padded)).toEqual([true, expected])
      expect(parse_constraint_or_real_expr(padded), JSON.stringify(padded)).toEqual([true, { tag: 'constraint', constraint: expected }])
    }
  })
  test('an expression for the evaluator is still read as an expression', () => {
    expect(parse_constraint_or_real_expr(' (Pr(A) + 1) ')).toEqual(parse_constraint_or_real_expr('(Pr(A) + 1)'))
    expect(parse_constraint_or_real_expr(' (Pr(A) + 1) ')[0]).toBe(true)
  })
  test('whitespace alone is still not a constraint', () => {
    expect(parse_constraint(' ')[0]).toBe(false)
    expect(parse_constraint('( )')[0]).toBe(false)
  })
})

describe('a line that is too long or too deep is a parse error, promptly', () => {
  const TOO_DEEP = 'Input is too long or too deeply nested to parse.'
  const chain = (n: number, operand: string, op: string) => Array.from({ length: n }, () => operand).join(op)
  test.each([
    ['+', '1'], [' + ', 'Pr(A)'], ['*', 'x'], ['-', 'x'], ['/', 'x'],
  ])('a chain of more than 256 operands joined by %j', (op, operand) => {
    for (const n of [257, 600, 2000]) {
      expect(parse_constraint(`${chain(n, operand, op)} = x`), `${n} operands`).toEqual([false, TOO_DEEP])
      expect(parse_constraint_or_real_expr(chain(n, operand, op)), `${n} operands`).toEqual([false, TOO_DEEP])
      expect(parse_real_expr(chain(n, operand, op)), `${n} operands`).toEqual([false, TOO_DEEP])
    }
    for (const n of [2, 100, 256]) {
      expect(parse_constraint(`${chain(n, operand, op)} = x`)[0], `${n} operands`).toBe(true)
      expect(parse_constraint_or_real_expr(chain(n, operand, op))[0], `${n} operands`).toBe(true)
    }
  })
  test('the limit is on nesting, so it also covers mixed and parenthesized chains', () => {
    expect(parse_constraint(`x = ${'-'.repeat(300)}y`)).toEqual([false, TOO_DEEP])
    expect(parse_constraint(`x = ${'('.repeat(300)}y${' + 1)'.repeat(300)}`)).toEqual([false, TOO_DEEP])
    expect(parse_constraint(`x = (${chain(200, 'y', '+')}) * (${chain(200, 'z', '-')})`)[0]).toBe(true)
    // Without the parentheses that is one chain of 400.
    expect(parse_constraint(`x = ${chain(200, 'y', '+')} * ${chain(200, 'z', '-')}`)).toEqual([false, TOO_DEEP])
    expect(parse_constraint(`${chain(200, 'y', '+')} = ${chain(200, 'z', '*')} & ${chain(200, 'w', '/')} > 0`)[0]).toBe(true)
    // A wide but shallow expression is fine: 300 products of two, added in groups.
    const group = `(${chain(100, 'x*y', ' + ')})`
    expect(parse_constraint(`${chain(100, group, ' + ')} = 1`)[0]).toBe(true)
  })
  test('parentheses alone do not count, and long conjunctions and sentences still parse', () => {
    expect(parse_constraint(`${'('.repeat(150)}x${')'.repeat(150)} >= 1`)[0]).toBe(true)
    expect(parse_constraint(chain(600, 'x = 1', ' & '))[0]).toBe(true)
    expect(parse_constraint(`Pr(${chain(600, 'A', ' v ')}) = 1`)[0]).toBe(true)
  })
  test('each comparison is still read the same way', () => {
    const tag = (input: string) => assert_parse_constraint(input).tag
    expect(tag('x = 1')).toBe('equal')
    expect(tag('x != 1')).toBe('not_equal')
    expect(tag('x ≠ 1')).toBe('not_equal')
    expect(tag('x < 1')).toBe('less_than')
    expect(tag('x > 1')).toBe('greater_than')
    expect(tag('x <= 1')).toBe('less_than_or_equal')
    expect(tag('x ≤ 1')).toBe('less_than_or_equal')
    expect(tag('x >= 1')).toBe('greater_than_or_equal')
    expect(tag('x ≥ 1')).toBe('greater_than_or_equal')
    expect(tag('x>-1')).toBe('greater_than')
    expect(tag('x<-1')).toBe('less_than')
    expect(tag('x > 1 > y > 2')).toBe('conditional')
    expect(tag('x = 1 <> y = 2')).toBe('biconditional')
    expect(tag('x = 1 <-> y = 2')).toBe('biconditional')
    for (const input of ['x > = 1', 'x < > 1', 'x =', '= 1', 'x > y > z', 'x <> 1', 'x ! = 1']) {
      expect(parse_constraint(input)[0], input).toBe(false)
    }
  })
  test('the left side of a comparison is parsed once per level of nesting, not once per comparison symbol', () => {
    // Counts how often the parser reads the innermost variable. Each `-(` is
    // two levels: a negation and a parenthesis.
    const levels = 40
    const input = `${'-('.repeat(levels)}x >= 1${')'.repeat(levels)}`
    let variable_reads = 0
    const original_exec = RegExp.prototype.exec
    const spy = vi.spyOn(RegExp.prototype, 'exec').mockImplementation(function (this: RegExp, text: string) {
      const match = original_exec.call(this, text)
      if (match !== null && this.source.includes('[a-z]+')) {
        variable_reads += 1
      }
      return match
    })
    try {
      expect(parse_constraint(input)[0]).toBe(true)
    } finally {
      spy.mockRestore()
    }
    // One read per level, plus the comparison itself. It used to be six per level.
    expect(variable_reads).toBeGreaterThan(0)
    expect(variable_reads).toBeLessThanOrEqual(2 * levels + 1)
  })
})

// The random parser tests cannot produce a numeral whose digits differ from
// its double, so these fixed cases cover that path.
describe('numerals reach the solver with the digits as typed', () => {
  test.each([
    ['0.99999999999999999', '0.99999999999999999'],
    ['1.00000000000000000001', '1.00000000000000000001'],
    ['2.0000000000000000001', '2.0000000000000000001'],
    [`0.${'0'.repeat(330)}1`, `0.${'0'.repeat(330)}1`],
    ['123456789012345678901234567890', '123456789012345678901234567890'],
    ['9007199254740993', '9007199254740993'],
    ['007', '7'],
    ['000.50', '0.50'],
    ['1.0', '1.0'],
    ['0.5', '0.5'],
    ['42', '42'],
  ])('%s', (typed, emitted) => {
    const parsed = parse_real_expr(typed)
    if (!parsed[0]) throw new Error(parsed[1])
    expect(parsed[1].tag).toBe('literal')
    expect(real_expr_to_smtlib(parsed[1])).toBe(emitted)
  })
})

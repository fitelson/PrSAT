// Unit tests for the exact number display helpers of text_to_display.ts
// (15 December 2026 code review: the integer square root that froze the page,
// and the decimal approximations that were wrong, NaN or Infinity).
//
// text_to_display.ts builds the page when it is imported, so it cannot be
// imported here. Its exact-number helpers are a self-contained stretch of
// pure BigInt functions between two marker comments; that stretch of the
// shipped source is compiled on its own and tested.
import { readFileSync } from 'node:fs'
import { fileURLToPath } from 'node:url'
import * as ts from 'typescript'
import { describe, expect, test } from 'vitest'

type SimplifiedQuadratic = {
  numeratorConstant: bigint
  numeratorSqrtCoeff: bigint
  squareFree: bigint
  denominator: bigint
  decimalText: string
}

type Helpers = {
  integer_sqrt: (n: bigint) => bigint
  rational_to_decimal_text: (n: bigint, d: bigint) => string
  negate_decimal_text: (text: string) => string
  quadratic_decimal_text: (constant: bigint, sqrt_coeff: bigint, radicand: bigint, denominator: bigint) => string
  simplifyQuadraticRoot: (a: bigint, b: bigint, c: bigint, index: number) => SimplifiedQuadratic
}

const load_helpers = (): Helpers => {
  const source = readFileSync(fileURLToPath(new URL('./text_to_display.ts', import.meta.url)), 'utf8')
  const start = source.indexOf('// --- exact number helpers ---')
  const end = source.indexOf('// --- end of exact number helpers ---')
  if (start < 0 || end < start) {
    throw new Error('The exact number helpers of text_to_display.ts are not between their two marker comments.')
  }
  const names = ['integer_sqrt', 'rational_to_decimal_text', 'negate_decimal_text', 'quadratic_decimal_text', 'simplifyQuadraticRoot']
  const compiled = ts.transpileModule(`${source.slice(start, end)}\nexport { ${names.join(', ')} }\n`, {
    compilerOptions: { target: ts.ScriptTarget.ES2020, module: ts.ModuleKind.CommonJS },
  }).outputText
  const module = { exports: {} as Helpers }
  new Function('module', 'exports', compiled)(module, module.exports)
  return module.exports
}

const { integer_sqrt, rational_to_decimal_text, negate_decimal_text, quadratic_decimal_text, simplifyQuadraticRoot } = load_helpers()

describe('integer_sqrt', () => {
  test('small values exhaustively', () => {
    for (let n = 0; n < 20000; n++) {
      const r = integer_sqrt(BigInt(n))
      expect(r * r <= BigInt(n) && (r + 1n) * (r + 1n) > BigInt(n)).toBe(true)
    }
  })
  test('around perfect squares of many sizes, quickly', () => {
    const started = Date.now()
    for (let digits = 1; digits <= 400; digits += 7) {
      const root = BigInt('9'.repeat(digits)) - 12345n > 0n ? BigInt('9'.repeat(digits)) - 12345n : 3n
      for (const delta of [-2n, -1n, 0n, 1n, 2n]) {
        const n = root * root + delta
        const r = integer_sqrt(n)
        expect(r * r <= n && (r + 1n) * (r + 1n) > n).toBe(true)
      }
    }
    expect(integer_sqrt(10n ** 400n + 1n)).toBe(10n ** 200n)
    // the reviewer's slow cases: 45-49 digit non-squares
    const r = integer_sqrt(1234567890123456789012345678901234567890123456789n)
    expect(r * r <= 1234567890123456789012345678901234567890123456789n).toBe(true)
    expect(Date.now() - started).toBeLessThan(2000)
  })
})

describe('rational_to_decimal_text', () => {
  const t = rational_to_decimal_text
  test('agrees with toFixed(4) on ordinary values', () => {
    const cases: [bigint, bigint][] = [[1n, 3n], [2n, 3n], [1n, 2n], [0n, 5n], [5n, 1n], [-1n, 3n], [1n, -3n], [-7n, -2n], [22n, 7n], [1n, 10000n], [9n, 10000n], [123456n, 1n], [99995n, 10000n], [1n, 8n], [3n, 16n], [12345678n, 1000n]]
    for (const [n, d] of cases) {
      expect(t(n, d)).toBe((Number(n) / Number(d)).toFixed(4))
    }
  })
  test('random agreement with toFixed(4) away from rounding ties', () => {
    let seed = 12345
    const rnd = () => { seed = (seed * 1103515245 + 12345) & 0x7fffffff; return seed }
    for (let i = 0; i < 20000; i++) {
      const n = BigInt(rnd() % 2000001 - 1000000)
      const d = BigInt(rnd() % 99991 + 1)
      const exact = t(n, d)
      const value = Number(n) / Number(d)
      // skip values whose 5th decimal region is within double noise of a tie, and tiny ones (scientific)
      const frac = Math.abs(value * 1e4) % 1
      if (Math.abs(frac - 0.5) < 1e-6 || (n !== 0n && Math.abs(value) < 0.00005)) continue
      expect(exact).toBe(value.toFixed(4))
    }
  })
  test('ties round away from zero', () => {
    expect(t(1n, 32n)).toBe('0.0313')     // 0.03125
    expect(t(-1n, 32n)).toBe('-0.0313')
    expect(t(100015n, 100000n)).toBe('1.0002')  // 1.00015 (the double is below the tie; toFixed says 1.0001)
  })
  test('small nonzero values keep significant digits', () => {
    expect(t(3n, 300001n)).toBe('1.0000e-5')     // 9.99997e-6
    expect(t(1n, 100000n)).toBe('1.0000e-5')
    expect(t(-1n, 100000n)).toBe('-1.0000e-5')
    expect(t(49999n, 1000000000n)).toBe('4.9999e-5')
    expect(t(5n, 100000n)).toBe('0.0001')        // 0.00005 rounds up, stays fixed
    expect(t(1n, 3n * 10n ** 40n)).toBe('3.3333e-41')
    expect(t(999996n, 10n ** 11n)).toBe('1.0000e-5')  // 9.99996e-6 -> carries
    expect(t(999994n, 10n ** 11n)).toBe('9.9999e-6')
  })
  test('huge values never overflow', () => {
    expect(t(3n ** 1024n, 2n ** 1024n)).toBe('2.0771e+180')   // (3/2)^1024
    expect(t(2n ** 1024n, 1n)).toBe('1.7977e+308')
    expect(t(10n ** 21n, 1n)).toBe('1.0000e+21')
    expect(t(10n ** 21n - 1n, 1n)).toBe('999999999999999999999.0000')
    expect(t(12345678901234567891n, 1n)).toBe('12345678901234567891.0000')
    expect(t(-(10n ** 400n), 3n)).toBe('-3.3333e+399')
    expect(t(99999n * 10n ** 30n + 5n * 10n ** 29n, 1n)).toBe('1.0000e+35')
  })
  test('scientific mantissa matches toExponential(4)', () => {
    let seed = 777
    const rnd = () => { seed = (seed * 1103515245 + 12345) & 0x7fffffff; return seed }
    for (let i = 0; i < 5000; i++) {
      const n = BigInt(rnd() % 9000 + 1)
      const d = BigInt(rnd() % 1000000 + 1) * 10n ** BigInt(5 + rnd() % 20)
      const value = Number(n) / Number(d)
      const m = Math.abs(value) / 10 ** Math.floor(Math.log10(Math.abs(value)))
      if (Math.abs((m * 1e4) % 1 - 0.5) < 1e-4) continue
      expect(t(n, d)).toBe(value.toExponential(4))
    }
  })
})

test('negate_decimal_text', () => {
  expect(negate_decimal_text('0.5000')).toBe('-0.5000')
  expect(negate_decimal_text('-0.5000')).toBe('0.5000')
  expect(negate_decimal_text('0.0000')).toBe('0.0000')
  expect(negate_decimal_text('1.0000e-5')).toBe('-1.0000e-5')
  expect(negate_decimal_text('-2.0000e+30')).toBe('2.0000e+30')
})

describe('quadratic roots', () => {
  test('golden ratio and friends match double arithmetic', () => {
    expect(simplifyQuadraticRoot(1n, 1n, -1n, 2).decimalText).toBe('0.6180')
    expect(simplifyQuadraticRoot(1n, 1n, -1n, 1).decimalText).toBe('-1.6180')
    expect(simplifyQuadraticRoot(2n, 0n, -1n, 2).decimalText).toBe('0.7071')
    expect(simplifyQuadraticRoot(2n, 0n, -1n, 1).decimalText).toBe('-0.7071')
    let seed = 99
    const rnd = () => { seed = (seed * 1103515245 + 12345) & 0x7fffffff; return seed }
    let checked = 0
    for (let i = 0; i < 20000; i++) {
      const a = (rnd() % 40) + 1, b = (rnd() % 201) - 100, c = (rnd() % 201) - 100
      const disc = b * b - 4 * a * c
      if (disc <= 0) continue
      for (const index of [1, 2]) {
        const value = (-b + (index === 1 ? -1 : 1) * Math.sqrt(disc)) / (2 * a)
        const frac = Math.abs(value * 1e4) % 1
        if (Math.abs(frac - 0.5) < 1e-6 || Math.abs(value) < 0.00005) continue
        const s = simplifyQuadraticRoot(BigInt(a), BigInt(b), BigInt(c), index)
        expect(s.decimalText).toBe(value.toFixed(4))
        // exact form really is the root: (den*x - nc)^2 = q^2 * sf  => check a*x^2+b*x+c = 0 in exact arithmetic
        // x = (nc + q√sf)/den: a(nc² + q² sf) + b nc den + c den² = 0 and (2 a nc + b den) q = 0 (or sf = 1)
        const { numeratorConstant: nc, numeratorSqrtCoeff: q, squareFree: sf, denominator: den } = s
        if (sf !== 1n) {
          expect(BigInt(a) * (nc * nc + q * q * sf) + BigInt(b) * nc * den + BigInt(c) * den * den).toBe(0n)
          expect((2n * BigInt(a) * nc + BigInt(b) * den) * q).toBe(0n)
        } else {
          const num = nc + q
          expect(BigInt(a) * num * num + BigInt(b) * num * den + BigInt(c) * den * den).toBe(0n)
        }
        expect(den > 0n).toBe(true)
        checked++
      }
    }
    expect(checked).toBeGreaterThan(10000)
  })
  test('a negative leading coefficient keeps the root order', () => {
    // -2x² + 1: roots -0.7071 (index 1) and +0.7071 (index 2)
    expect(simplifyQuadraticRoot(-2n, 0n, 1n, 1).decimalText).toBe('-0.7071')
    expect(simplifyQuadraticRoot(-2n, 0n, 1n, 2).decimalText).toBe('0.7071')
    const s = simplifyQuadraticRoot(-2n, 0n, 1n, 1)
    expect(s.numeratorSqrtCoeff < 0n && s.denominator > 0n).toBe(true)
    expect(simplifyQuadraticRoot(-1n, -1n, 1n, 2)).toEqual(simplifyQuadraticRoot(1n, 1n, -1n, 2))
  })
  test('nearly cancelling terms (the reviewer\'s cases)', () => {
    // x² - 1e13 x + 1234567890123 = 0, smaller root 0.12345678901230152...
    expect(simplifyQuadraticRoot(1n, -(10n ** 13n), 1234567890123n, 1).decimalText).toBe('0.1235')
    expect(simplifyQuadraticRoot(1n, -(10n ** 15n), 123456789012345n, 1).decimalText).toBe('0.1235')
    expect(simplifyQuadraticRoot(1n, -(10n ** 17n), 12345678901234567n, 1).decimalText).toBe('0.1235')
    expect(simplifyQuadraticRoot(1n, -(10n ** 13n), 1234567890123n, 2).decimalText).toBe('9999999999999.8765')
    // tiny root: x² - 1e20 x + 1 = 0 -> 1e-20
    expect(simplifyQuadraticRoot(1n, -(10n ** 20n), 1n, 1).decimalText).toBe('1.0000e-20')
    // 1 - a_1 for the Pr version
    expect(quadratic_decimal_text(2n, -1n, 2n, 2n)).toBe('0.2929')
  })
  test('huge coefficients are fast (the freeze)', () => {
    const started = Date.now()
    // discriminant with a 50-digit cofactor that has no small square factor
    const big = 31415926535897932384626433832795028841971693993751n
    const s = simplifyQuadraticRoot(big, 0n, -2n * big, 2)  // x² = 2 -> √2
    expect(s.decimalText).toBe('1.4142')
    const s2 = simplifyQuadraticRoot(1n, -2n * big, big * big - 2n, 1)  // big - √2
    expect(s2.squareFree).toBe(2n)
    const s3 = simplifyQuadraticRoot(1n, 0n, -(10n ** 400n + 1n), 2)  // √(10^400+1): beyond double range
    expect(s3.decimalText).toBe('1.0000e+200')
    expect(Date.now() - started).toBeLessThan(3000)
  })
})

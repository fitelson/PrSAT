// Conservative fallback for an evaluation that Z3 could not simplify.
// All endpoints are integers in units of 10^-32. Round outwards at every
// operation. The four-place strings on screen are never inputs here.
import { checked_integer_exponent, type TruthTable } from './pr_sat'
import { rational_to_decimal_text, integer_sqrt } from './model_numbers'
import type { ConstraintOrRealExpr, PrSat } from './types'
import type { ModelAssignmentOutput, FancyEvaluatorOutput } from './z3_integration'

type Bounds = readonly [bigint, bigint]
const scale = 10n ** 32n
const zero: Bounds = [0n, 0n]
const one: Bounds = [scale, scale]
const roots = new WeakMap<ModelAssignmentOutput, Bounds>()
class Inconclusive extends Error {}
const check = (n: bigint) => {
  if (n > max || n < -max) throw new Inconclusive()
  return n
}
const max = 1n << 8192n
const floor = (n: bigint, d: bigint): bigint => {
  if (d < 0n) return floor(-n, -d)
  if (d === 0n) throw new Inconclusive()
  return n / d - (n % d < 0n ? 1n : 0n)
}
const ceil = (n: bigint, d: bigint) => -floor(-n, d)
const ratio = (n: bigint, d: bigint): Bounds => [floor(n * scale, d), ceil(n * scale, d)]
const sum = (a: Bounds, b: Bounds): Bounds => [a[0] + b[0], a[1] + b[1]]
const neg = (a: Bounds): Bounds => [-a[1], -a[0]]
const mul = (a: Bounds, b: Bounds): Bounds => {
  const products = [a[0]*b[0], a[0]*b[1], a[1]*b[0], a[1]*b[1]]
  return [check(floor(products.reduce((x,y) => x < y ? x : y), scale)),
    check(ceil(products.reduce((x,y) => x > y ? x : y), scale))]
}
const div = (a: Bounds, b: Bounds): Bounds => {
  if (b[0] <= 0n && b[1] >= 0n) throw new Inconclusive()
  return mul(a, [floor(scale*scale, b[1]), ceil(scale*scale, b[0])])
}

// Copy Z3's rational bounds while the numeral is available. Do not retain
// solver objects or call into an interrupted engine during fallback.
export const remember_root_bounds = (value: ModelAssignmentOutput, lo: string, hi: string) => {
  const [ln, ld = '1'] = lo.split('/')
  const [hn, hd = '1'] = hi.split('/')
  roots.set(value, [floor(BigInt(ln)*scale, BigInt(ld)), ceil(BigInt(hn)*scale, BigInt(hd))])
}

const number = (v: ModelAssignmentOutput | undefined): Bounds => {
  if (!v) throw new Inconclusive()
  if (v.tag === 'literal') {
    const text = v.source ?? String(v.value)
    if (text.length > 2048 || !/^-?\d+(\.\d+)?$/.test(text)) throw new Inconclusive()
    return ratio(BigInt(text.replace('.', '')), 10n ** BigInt(text.split('.')[1]?.length ?? 0))
  }
  if (v.tag === 'negative') return neg(number(v.inner))
  if (v.tag === 'rational') return div(number(v.numerator), number(v.denominator))
  const stored = roots.get(v)
  if (stored) return stored
  if (v.tag === 'generic-root-obj' && v.degree === 2 && (v.index === 1 || v.index === 2)) {
    const [a,b,c] = (v.coefficient_sources ?? v.coefficients).map(BigInt)
    if (a === 0n) throw new Inconclusive()
    const delta = check(b)*b - 4n*check(a)*check(c)
    if (delta < 0n) throw new Inconclusive()
    const r = integer_sqrt(delta * scale * scale)
    const radical: Bounds = [r, r + 1n]
    return div(sum(ratio(-b,1n), (v.index === 2) === (a > 0n) ? radical : neg(radical)), ratio(2n*a, 1n))
  }
  throw new Inconclusive()
}

export function definitely_positive(cell: ModelAssignmentOutput): boolean {
  try { return number(cell)[0] > 0n }
  catch (error) {
    if (error instanceof Inconclusive) return false
    throw error
  }
}

export function bounded_evaluation(
  tt: TruthTable, input: ConstraintOrRealExpr, cells: Record<number, ModelAssignmentOutput>,
  variables: Record<string, ModelAssignmentOutput>,
): FancyEvaluatorOutput | undefined {
  const cache = new Map<number, Bounds>()
  const deadline = performance.now() + 50
  const budget = () => { if (performance.now() > deadline) throw new Inconclusive() }
  const state = (i: number): Bounds => {
    budget()
    let interval = cache.get(i)
    if (!interval) {
      // The last row may be an unsimplified 1 - sum(other rows).
      if (i === tt.n_states() - 1 && cells[i]?.tag === 'unknown') {
        interval = one
        for (let j = 0; j < i; j++) interval = sum(interval, neg(state(j)))
      } else interval = number(cells[i])
      cache.set(i, interval)
    }
    return interval
  }
  const mass = (rows: readonly number[]) => rows.reduce<Bounds>((p, i) => sum(p, state(i)), zero)
  const real = (e: PrSat['RealExpr']): Bounds => {
    budget()
    switch (e.tag) {
      case 'literal': return number(e)
      case 'variable': return number(variables[e.id])
      case 'state_variable_sum': return mass(e.indices)
      case 'probability': return mass(tt.compute_dnf(e.arg))
      case 'given_probability': return div(mass(tt.compute_dnf({tag: 'conjunction', left: e.arg, right: e.given})), mass(tt.compute_dnf(e.given)))
      case 'negative': return neg(real(e.expr))
      case 'plus': return sum(real(e.left), real(e.right))
      case 'minus': return sum(real(e.left), neg(real(e.right)))
      case 'multiply': return mul(real(e.left), real(e.right))
      case 'divide': return div(real(e.numerator), real(e.denominator))
      case 'power': {
        const k = checked_integer_exponent(e.base, e.exponent)
        let base = real(e.base), out = one
        for (let n = Math.abs(k); n; n = Math.floor(n/2)) {
          if (n % 2) out = mul(out, base)
          if (n > 1) base = mul(base, base)
        }
        return k < 0 ? div(one, out) : out
      }
    }
  }
  const holds = (c: PrSat['Constraint']): boolean => {
    if (c.tag === 'negation') return !holds(c.constraint)
    if (c.tag === 'conjunction' || c.tag === 'disjunction' || c.tag === 'conditional' || c.tag === 'biconditional') {
      // Evaluate both sides. Any possible undefined term must make us
      // abstain, including underneath a negation or a short-circuit.
      const a = holds(c.left), b = holds(c.right)
      return c.tag === 'conjunction' ? a && b : c.tag === 'disjunction' ? a || b : c.tag === 'conditional' ? !a || b : a === b
    }
    const [lo, hi] = sum(real(c.left), neg(real(c.right)))
    const order = lo > 0n ? 1 : hi < 0n ? -1 : lo === 0n && hi === 0n ? 0 : undefined
    if (order === undefined) throw new Inconclusive()
    return c.tag === 'equal' ? order === 0 : c.tag === 'not_equal' ? order !== 0 :
      c.tag === 'greater_than' ? order > 0 : c.tag === 'less_than' ? order < 0 :
      c.tag === 'greater_than_or_equal' ? order >= 0 : order <= 0
  }
  try {
    if (input.tag === 'constraint') return {tag: 'bool-result', result: holds(input.constraint)}
    const [lo, hi] = real(input.real_expr)
    const decimal = rational_to_decimal_text(lo, scale)
    if (decimal === rational_to_decimal_text(hi, scale)) return {tag: 'approximation', decimal}
  } catch (error) {
    if (!(error instanceof Inconclusive)) throw error
  }
  return undefined
}

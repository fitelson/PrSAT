// Alternative solver inputs and the order in which a solve tries them.
//
// The usual input has one unknown per state of the truth table (a_1 ... a_n,
// the last one eliminated). Each input here is an exact reformulation of the
// same problem: it has the same models over a_1 ... a_n and so the same
// verdict. Run time on these nonlinear problems depends very strongly on the
// form of the input and on Z3's variable order, so a solve tries several
// short attempts first and then the usual input with the full time limit.
import { constraint_to_smtlib, guard_div0_conditions_in_constraint, real_variable_id, state_index_id, translate, TruthTable } from './pr_sat'
import { s_to_string } from './s'
import type { PrSat } from './types'

type RealExpr = PrSat['RealExpr']
type Constraint = PrSat['Constraint']
type StateSum = Extract<RealExpr, { tag: 'state_variable_sum' }>

/**
 * `terms`: the unknowns are the probabilities that occur in the problem, such
 * as Pr(X & Y), completed by single states; every state probability is an
 * exact linear combination of them. `terms_cleared` does the same after
 * clearing every comparison of fractions.
 */
export type SolverInputKind = 'terms' | 'terms_cleared'

export type SolverStrategy =
  | { tactic: 'default' }
  | { tactic: 'qfnra-nlsat', params?: Record<string, number | boolean> }
  | { tactic: 'smt' }

export type PortfolioStep = { input: 'states' | SolverInputKind, strategy: SolverStrategy, ms: number }

/**
 * The attempts made before the usual input gets the rest of the time limit.
 * Chosen from timings of the 51 problems in probability_table_generator_inputs.txt,
 * each with and without Regular, in the browser's Z3 build: every one of those
 * 102 cases is answered within its slice with a threefold margin. Together the
 * slices take 8.5 s, within 15% of the default 60-second limit; for a shorter
 * limit they are scaled down (PORTFOLIO_SHARE in z3_integration.ts).
 */
export const PORTFOLIO: readonly PortfolioStep[] = [
  { input: 'terms', strategy: { tactic: 'default' }, ms: 250 },
  { input: 'terms', strategy: { tactic: 'qfnra-nlsat', params: { reorder: false } }, ms: 250 },
  { input: 'terms', strategy: { tactic: 'qfnra-nlsat', params: { variable_ordering_strategy: 2 } }, ms: 1000 },
  { input: 'states', strategy: { tactic: 'qfnra-nlsat', params: { variable_ordering_strategy: 1 } }, ms: 250 },
  { input: 'terms', strategy: { tactic: 'smt' }, ms: 250 },
  { input: 'terms_cleared', strategy: { tactic: 'default' }, ms: 500 },
  { input: 'states', strategy: { tactic: 'qfnra-nlsat', params: { variable_ordering_strategy: 1 } }, ms: 3000 },
  { input: 'terms_cleared', strategy: { tactic: 'default' }, ms: 3000 },
]

// ---------- exact rationals ----------
type Q = { n: bigint, d: bigint }
const gcd = (a: bigint, b: bigint): bigint => {
  a = a < 0n ? -a : a; b = b < 0n ? -b : b
  while (b) [a, b] = [b, a % b]
  return a
}
const q = (n: bigint, d = 1n): Q => {
  if (d < 0n) { n = -n; d = -d }
  const g = gcd(n, d) || 1n
  return { n: n / g, d: d / g }
}
const ZERO = q(0n), ONE = q(1n)
const add_q = (a: Q, b: Q): Q => q(a.n * b.d + b.n * a.d, a.d * b.d)
const sub_q = (a: Q, b: Q): Q => q(a.n * b.d - b.n * a.d, a.d * b.d)
const mul_q = (a: Q, b: Q): Q => q(a.n * b.n, a.d * b.d)
const div_q = (a: Q, b: Q): Q => q(a.n * b.d, a.d * b.n)
const is_zero = (a: Q): boolean => a.n === 0n

// ---------- AST helpers ----------
const lit = (value: bigint): RealExpr => ({ tag: 'literal', value: Number(value), source: value.toString() })
const coefficient = (c: Q): RealExpr => {
  const size = q(c.n < 0n ? -c.n : c.n, c.d)
  const positive: RealExpr = size.d === 1n ? lit(size.n) : { tag: 'divide', numerator: lit(size.n), denominator: lit(size.d) }
  return c.n < 0n ? { tag: 'negative', expr: positive } : positive
}
const sum = (terms: RealExpr[]): RealExpr => terms.length === 0 ? lit(0n) : terms.reduce((left, right) => ({ tag: 'plus', left, right }))
const product = (factors: RealExpr[]): RealExpr => factors.length === 0 ? lit(1n) : factors.reduce((left, right) => ({ tag: 'multiply', left, right }))
const times = (e: RealExpr, factors: RealExpr[]): RealExpr => factors.length === 0 ? e : product([e, ...factors])

const map_real = (e: RealExpr, f: (svs: StateSum) => RealExpr): RealExpr => {
  switch (e.tag) {
    case 'state_variable_sum': return f(e)
    case 'literal': case 'variable': case 'probability': case 'given_probability': return e
    case 'negative': return { ...e, expr: map_real(e.expr, f) }
    case 'power': return { ...e, base: map_real(e.base, f) }
    case 'divide': return { ...e, numerator: map_real(e.numerator, f), denominator: map_real(e.denominator, f) }
    default: return { ...e, left: map_real(e.left, f), right: map_real(e.right, f) }
  }
}
const map_constraint = (c: Constraint, f: (e: RealExpr) => RealExpr, g: (c: Constraint) => Constraint = x => x): Constraint => {
  switch (c.tag) {
    case 'negation': return g({ ...c, constraint: map_constraint(c.constraint, f, g) })
    case 'conjunction': case 'disjunction': case 'conditional': case 'biconditional':
      return g({ ...c, left: map_constraint(c.left, f, g), right: map_constraint(c.right, f, g) })
    default: return g({ ...c, left: f(c.left), right: f(c.right) })
  }
}

/** True when the expression is never negative in a probability model. */
const nonnegative = (e: RealExpr): boolean => {
  switch (e.tag) {
    case 'state_variable_sum': return true
    case 'literal': return e.value >= 0
    case 'plus': case 'multiply': return nonnegative(e.left) && nonnegative(e.right)
    case 'divide': return nonnegative(e.numerator) && nonnegative(e.denominator)
    case 'power': return nonnegative(e.base)
    default: return false
  }
}

// ---------- clearing fractions ----------
// Every expression is written as a numerator over a list of denominator
// factors, and each comparison is multiplied through: by a factor once when it
// cannot be negative, by its square otherwise. This is exact wherever every
// denominator is nonzero, and each comparison sits in a conjunction with the
// guards that say exactly that (guard_div0_conditions_in_constraint).
type Fraction = { n: RealExpr, d: RealExpr[] }
const key = (e: RealExpr): string => JSON.stringify(e)
const without = (all: RealExpr[], remove: RealExpr[]): RealExpr[] => {
  const rest = [...all]
  for (const r of remove) {
    const i = rest.findIndex(x => key(x) === key(r))
    if (i >= 0) rest.splice(i, 1)
  }
  return rest
}
const common = (a: RealExpr[], b: RealExpr[]): RealExpr[] => {
  const rest = [...b], shared: RealExpr[] = []
  for (const x of a) {
    const i = rest.findIndex(y => key(y) === key(x))
    if (i >= 0) { shared.push(x); rest.splice(i, 1) }
  }
  return shared
}
const MAX_CLEARED_POWER = 8
const fraction = (e: RealExpr): Fraction | undefined => {
  switch (e.tag) {
    case 'literal': case 'variable': case 'state_variable_sum': return { n: e, d: [] }
    case 'negative': {
      const a = fraction(e.expr)
      return a && { n: { tag: 'negative', expr: a.n }, d: a.d }
    }
    case 'plus': case 'minus': {
      const a = fraction(e.left), b = fraction(e.right)
      if (!a || !b) return undefined
      const shared = common(a.d, b.d), da = without(a.d, shared), db = without(b.d, shared)
      return { n: { tag: e.tag, left: times(a.n, db), right: times(b.n, da) }, d: [...shared, ...da, ...db] }
    }
    case 'multiply': {
      const a = fraction(e.left), b = fraction(e.right)
      return a && b ? { n: { tag: 'multiply', left: a.n, right: b.n }, d: [...a.d, ...b.d] } : undefined
    }
    case 'divide': {
      const a = fraction(e.numerator), b = fraction(e.denominator)
      return a && b ? { n: times(a.n, b.d), d: [...a.d, b.n] } : undefined
    }
    case 'power': {
      const a = fraction(e.base)
      const k = e.exponent.tag === 'literal' ? e.exponent.value
        : e.exponent.tag === 'negative' && e.exponent.expr.tag === 'literal' ? -e.exponent.expr.value : NaN
      if (!a || !Number.isInteger(k) || Math.abs(k) > MAX_CLEARED_POWER) return undefined
      const size = Math.abs(k)
      if (size === 0) return { n: lit(1n), d: [] }
      const n = product(Array.from({ length: size }, () => a.n))
      const d = Array.from({ length: size }, () => a.d).flat()
      return k > 0 ? { n, d } : { n: product(d), d: [n] }
    }
    default: return undefined
  }
}
const clear_fractions = (c: Constraint): Constraint => map_constraint(c, e => e, node => {
  if (node.tag === 'negation' || node.tag === 'conjunction' || node.tag === 'disjunction' || node.tag === 'conditional' || node.tag === 'biconditional') return node
  const l = fraction(node.left), r = fraction(node.right)
  if (!l || !r || (l.d.length === 0 && r.d.length === 0)) return node
  const shared = common(l.d, r.d), dl = without(l.d, shared), dr = without(r.d, shared)
  const signed = (xs: RealExpr[]): RealExpr[] => xs.filter(x => !nonnegative(x))
  const unsigned = (xs: RealExpr[]): RealExpr[] => xs.filter(nonnegative)
  // Multiply both sides by each positive factor once and by every other factor squared.
  const left = times(l.n, [...unsigned(dr), ...signed(dr), ...signed(dr), ...signed(dl), ...signed(shared)])
  const right = times(r.n, [...unsigned(dl), ...signed(dl), ...signed(dl), ...signed(dr), ...signed(shared)])
  return { ...node, left, right }
})

// ---------- term coordinates ----------
// Beyond this the exact elimination is not worth its cost.
const MAX_STATES_FOR_TERMS = 64

/**
 * New unknowns: the state sums that occur in the constraints, completed by
 * single states, so that every state probability is an exact linear
 * combination of them. Undefined when there is no compound term to use.
 */
const term_basis = (n: number, sets: number[][]) => {
  if (n > MAX_STATES_FOR_TERMS) return undefined
  const reduced: { pivot: number, row: Q[] }[] = []
  const independent = (vector: Q[]): boolean => {
    const row = [...vector]
    for (const r of reduced) {
      if (is_zero(row[r.pivot])) continue
      const factor = row[r.pivot]
      for (let k = 0; k < n; k++) row[k] = sub_q(row[k], mul_q(factor, r.row[k]))
    }
    const pivot = row.findIndex(x => !is_zero(x))
    if (pivot === -1) return false
    const lead = row[pivot]
    reduced.push({ pivot, row: row.map(x => div_q(x, lead)) })
    return true
  }
  const indicator = (set: number[]): Q[] => {
    const v: Q[] = Array.from({ length: n }, () => ZERO)
    for (const i of set) v[i] = ONE
    return v
  }
  // name undefined: the row of all ones, whose value is the constant 1.
  const rows: { vector: Q[], name: string | undefined }[] = []
  const everything = indicator(Array.from({ length: n }, (_, i) => i))
  independent(everything)
  rows.push({ vector: everything, name: undefined })
  let terms = 0
  for (const set of sets) {
    if (set.length <= 1 || set.length >= n) continue
    const vector = indicator(set)
    if (independent(vector)) rows.push({ vector, name: `t_${++terms}` })
  }
  if (terms === 0) return undefined
  for (let i = 0; i < n && rows.length < n; i++) {
    const vector = indicator([i])
    if (independent(vector)) rows.push({ vector, name: state_index_id(i) })
  }
  // Invert the matrix of rows by Gauss-Jordan elimination: a = inverse * y.
  const m = rows.map((r, i) => [...r.vector, ...Array.from({ length: n }, (_, k) => k === i ? ONE : ZERO)])
  for (let col = 0; col < n; col++) {
    let p = col
    while (p < n && is_zero(m[p][col])) p++
    if (p === n) throw new Error('The term basis is singular.')
    ;[m[col], m[p]] = [m[p], m[col]]
    const lead = m[col][col]
    m[col] = m[col].map(x => div_q(x, lead))
    for (let r = 0; r < n; r++) {
      if (r === col || is_zero(m[r][col])) continue
      const factor = m[r][col]
      m[r] = m[r].map((x, k) => sub_q(x, mul_q(factor, m[col][k])))
    }
  }
  const inverse = m.map(r => r.slice(n))
  /** The sum of the given states, in the new unknowns. */
  const affine = (set: number[]): RealExpr => {
    const parts: RealExpr[] = []
    for (let k = 0; k < n; k++) {
      let c = ZERO
      for (const i of set) c = add_q(c, inverse[i][k])
      if (is_zero(c)) continue
      const name = rows[k].name
      if (name === undefined) { parts.push(coefficient(c)); continue }
      const unknown: RealExpr = { tag: 'variable', id: `@${name}` }
      parts.push(c.n === c.d ? unknown : c.n === -c.d ? { tag: 'negative', expr: unknown } : { tag: 'multiply', left: coefficient(c), right: unknown })
    }
    return sum(parts)
  }
  return { names: rows.map(r => r.name), terms, affine }
}

const state_sets = (constraints: Constraint[]): number[][] => {
  const seen = new Map<string, number[]>()
  const visit = (e: RealExpr): RealExpr => map_real(e, svs => {
    const sorted = [...svs.indices].sort((a, b) => a - b)
    seen.set(sorted.join(','), sorted)
    return svs
  })
  constraints.forEach(c => map_constraint(c, visit))
  return [...seen.values()]
}

/**
 * The SMT-LIB input of the given kind, or undefined when it does not apply
 * (no compound probability term, or too many states). Every state a_i is
 * declared, so a model gives the probability of every state directly.
 */
export const solver_input = (tt: TruthTable, constraints: Constraint[], regular: boolean, kind: SolverInputKind): string | undefined => {
  const n = tt.n_states()
  let guarded = translate(tt, constraints).map(guard_div0_conditions_in_constraint)
  if (kind === 'terms_cleared') guarded = guarded.map(clear_fractions)
  const basis = term_basis(n, state_sets(guarded))
  if (basis === undefined) return undefined
  // Unknown names are marked with '@' so that they bypass the v_ prefix of user variables.
  const emit = (c: Constraint): string => s_to_string(constraint_to_smtlib(c), false).split(real_variable_id('@')).join('')
  const state = (i: number): RealExpr => ({ tag: 'variable', id: `@${state_index_id(i)}` })
  const lines: string[] = ['(set-logic QF_NRA)']
  for (const id of tt.variables.real) lines.push(`(declare-const ${real_variable_id(id)} Real)`)
  for (let i = 0; i < n; i++) lines.push(`(declare-const ${state_index_id(i)} Real)`)
  for (let k = 1; k <= basis.terms; k++) lines.push(`(declare-const t_${k} Real)`)
  const kept = new Set(basis.names.filter((name): name is string => name !== undefined && !name.startsWith('t_')))
  for (let i = 0; i < n; i++) {
    if (!kept.has(state_index_id(i))) lines.push(`(assert ${emit({ tag: 'equal', left: state(i), right: basis.affine([i]) })})`)
  }
  for (let i = 0; i < n; i++) lines.push(`(assert ${emit({ tag: regular ? 'greater_than' : 'greater_than_or_equal', left: state(i), right: lit(0n) })})`)
  for (const c of guarded) lines.push(`(assert ${emit(map_constraint(c, e => map_real(e, svs => basis.affine(svs.indices))))})`)
  return lines.join('\n')
}

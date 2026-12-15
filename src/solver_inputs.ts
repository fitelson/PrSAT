// Exact structural reductions, alternative solver inputs, and portfolio plan
// for classical PrSAT 3.1.
//
// The usual input declares one unknown per truth-table state (a_1 .. a_n,
// eliminating the last one). Before falling back to that input, a solve builds
// exact reformulations (and 100%-sound one-sided monotonicity shortcuts):
//   1. Junction-tree (chordal clique) decomposition across letter co-occurrence
//      clusters, reducing 2^(sum k_j) states to sum 2^(k_j) marginal states.
//   2. Coarsest distinguishing partition (quotient sigma-algebra) per clique,
//      merging states indistinguishable on every event and separator letter.
//   3. Top-level zero-state propagation and sound constant folding (with
//      instant UNSAT detection when a forced-zero bucket is known positive).
//   4. Pure linear fast path (QF_LRA) when cleared constraints have degree <= 1.
//   5. Projective scaling (homogeneous and generalized projective) when a
//      strictly positive state is known, eliminating the sum=1 hyperplane.
//   6. Term-coordinate reformulations (terms / terms_cleared) and preprocessed
//      Z3 5.5.0 nlsat tactic pipelines.
// Every SAT model from a reduced or projective input is lifted exactly back to
// all 2^N original truth-table states (preserving Regularity a_i > 0 and exact
// algebraic irrationals).
import {
  constraint_to_smtlib,
  constraints_to_smtlib_lines,
  eliminate_state_variable_index,
  enrich_constraints,
  guard_div0_conditions_in_constraint,
  letter_string,
  real_variable_id,
  state_index_id,
  translate,
  TruthTable,
} from './pr_sat'
import { s_to_string } from './s'
import type { PrSat, SentenceMap } from './types'

type Sentence = PrSat['Sentence']
type RealExpr = PrSat['RealExpr']
type Constraint = PrSat['Constraint']
type Letter = SentenceMap['letter']
type StateSum = Extract<RealExpr, { tag: 'state_variable_sum' }>

export type SolverInputKind = 'terms' | 'terms_cleared'

export type SolverStrategy =
  | { tactic: 'qflra' }
  | { tactic: 'default' }
  | { tactic: 'qfnra-nlsat', params?: Record<string, number | boolean> }
  | { tactic: 'pre-nlsat', params?: Record<string, number | boolean> }
  | { tactic: 'smt' }

export type AttemptAccept = 'both' | 'sat-only' | 'unsat-only'

/**
 * Exact recipe for lifting a SAT model on reduced or projective variables back
 * to the full 2^N original truth-table states a_0 .. a_{n-1}.
 */
export type ReducedBucketExpr =
  | { kind: 'zero' }
  | { kind: 'one' }
  | { kind: 'var', name: string }
  | { kind: 'elim', others: string[] }

export type ModelLift =
  | { kind: 'direct' }
  | {
    kind: 'reduced'
    cliques: Array<{
      // Original state index i -> bucket index in this clique.
      state_to_bucket: number[]
      // Number of clique-local states merged into each bucket (all >= 1).
      bucket_sizes: number[]
      // Exact formula for each bucket's variable in the reduced Z3 model.
      bucket_exprs: ReducedBucketExpr[]
    }>
    // When true (single clique), divide every bucket by the sum of all buckets.
    projective: boolean
    // Junction-tree separator marginals (computed in clique_a).
    separators: Array<{
      clique_a: number
      // Original state index i -> separator assignment id (0 .. 2^|S|-1).
      state_to_sep_id: number[]
      // Separator assignment id -> bucket indices in clique_a matching it.
      sep_buckets: number[][]
    }>
  }

export type PlannedAttempt = {
  smtlib: string
  strategy: SolverStrategy
  ms: number
  accept?: AttemptAccept
  lift?: ModelLift
  // When true (e.g. exact QF_LRA fast path), give the attempt the full solve budget.
  full_budget?: boolean
  /** Optional cap as a fraction of remaining time (excluded from `planned` scaling). */
  remaining_share?: number
  /** Sound unsat-only case split: returns UNSAT iff every branch returns UNSAT. */
  unsat_branches?: string[]
}

export type SolverPlan = {
  instant_unsat: boolean
  attempts: PlannedAttempt[]
  fallback_smtlib: string
  fallback_lift: ModelLift
}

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
const lit_num = (value: number): RealExpr => ({ tag: 'literal', value, ...(Number.isInteger(value) ? { source: value.toString() } : {}) })
// A literal's `value` is a double and can be rounded: 0.99999999999999999 has
// the value 1, and a number below about 2.5e-324 has the value 0. `source`,
// when present, holds the digits as typed (the parser keeps it whenever the
// double does not print back as those digits). Every test of what a literal
// IS goes through its exact value; `undefined` means "not known exactly", and
// each caller then takes the cautious branch.
const literal_exact = (l: { value: number, source?: string }): Q | undefined => {
  const text = l.source ?? (Number.isFinite(l.value) ? l.value.toString() : undefined)
  const m = text === undefined ? null : /^(\d+)(?:\.(\d+))?$/.exec(text.trim())
  return m === null ? undefined : q(BigInt(m[1] + (m[2] ?? '')), 10n ** BigInt((m[2] ?? '').length))
}
/** The literal is exactly the integer `v`. */
const is_lit = (e: RealExpr, v: number): boolean => {
  if (e.tag !== 'literal') return false
  const exact = literal_exact(e)
  return exact !== undefined && exact.d === 1n && exact.n === BigInt(v)
}
/** The literal is known to be greater than zero. */
const lit_positive = (e: { value: number, source?: string }): boolean => {
  const exact = literal_exact(e)
  return exact !== undefined && exact.n > 0n
}
/** The exponent as an exact integer, or NaN. */
const integer_exponent = (e: RealExpr): number => {
  const inner = e.tag === 'negative' ? e.expr : e
  if (inner.tag !== 'literal') return NaN
  const exact = literal_exact(inner)
  if (exact === undefined || exact.d !== 1n || exact.n > BigInt(Number.MAX_SAFE_INTEGER)) return NaN
  return e.tag === 'negative' ? -Number(exact.n) : Number(exact.n)
}

const coefficient = (c: Q): RealExpr => {
  const size = q(c.n < 0n ? -c.n : c.n, c.d)
  const positive: RealExpr = size.d === 1n ? lit(size.n) : { tag: 'divide', numerator: lit(size.n), denominator: lit(size.d) }
  return c.n < 0n ? { tag: 'negative', expr: positive } : positive
}
const sum = (terms: RealExpr[]): RealExpr => terms.length === 0 ? lit(0n) : terms.reduce((left, right) => ({ tag: 'plus', left, right }))
/**
 * A non-empty sum as a balanced tree. A table of 12 letters has sums of 4095
 * terms; as a left-nested chain each later pass would recurse that deep and
 * could run out of stack, losing the reduction.
 */
const balanced_sum = (terms: RealExpr[], from = 0, to = terms.length): RealExpr => {
  if (to - from === 1) return terms[from]
  const middle = (from + to) >> 1
  return { tag: 'plus', left: balanced_sum(terms, from, middle), right: balanced_sum(terms, middle, to) }
}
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
const nonnegative_expr = (e: RealExpr, is_nonneg_var: (id: string) => boolean = () => false): boolean => {
  switch (e.tag) {
    case 'state_variable_sum': return true
    case 'variable': return is_nonneg_var(e.id)
    case 'literal': return e.value >= 0
    case 'plus': case 'multiply': return nonnegative_expr(e.left, is_nonneg_var) && nonnegative_expr(e.right, is_nonneg_var)
    case 'divide': return nonnegative_expr(e.numerator, is_nonneg_var) && nonnegative_expr(e.denominator, is_nonneg_var)
    case 'power': return nonnegative_expr(e.base, is_nonneg_var)
    default: return false
  }
}

// 2: strictly positive in every model of the current reduction; 1: never
// negative; 0: not known. One pass over the expression (testing each side of
// every sum separately is quadratic in the length of a sum).
const sign_class = (e: RealExpr, positive_vars: ReadonlySet<string>): 0 | 1 | 2 => {
  const both = (a: RealExpr, b: RealExpr): 0 | 1 | 2 => {
    const l = sign_class(a, positive_vars)
    if (l === 0) return 0
    const r = sign_class(b, positive_vars)
    return r === 0 ? 0 : l === 2 && r === 2 ? 2 : 1
  }
  switch (e.tag) {
    case 'literal': return lit_positive(e) ? 2 : e.value >= 0 ? 1 : 0
    case 'variable': return positive_vars.has(e.id) ? 2 : e.id.startsWith('@b_') ? 1 : 0
    case 'state_variable_sum': return 1
    case 'plus': {
      const l = sign_class(e.left, positive_vars)
      if (l === 0) return 0
      const r = sign_class(e.right, positive_vars)
      return r === 0 ? 0 : l === 2 || r === 2 ? 2 : 1
    }
    case 'multiply': return both(e.left, e.right)
    case 'divide': return both(e.numerator, e.denominator)
    case 'power': return sign_class(e.base, positive_vars)
    default: return 0
  }
}

/** True when the expression is guaranteed strictly positive in every model of the current reduction. */
const strictly_positive_expr = (e: RealExpr, positive_vars: ReadonlySet<string>): boolean => sign_class(e, positive_vars) === 2

/**
 * The two expressions are the same expression. It stops at the first
 * difference, so it is cheap on the usual case of two unlike operands (turning
 * both into text at every node is quadratic along a chain of subtractions).
 */
const same_expr = (a: RealExpr, b: RealExpr): boolean => {
  if (a === b) return true
  if (a.tag !== b.tag) return false
  switch (a.tag) {
    case 'literal': return b.tag === 'literal' && a.source === b.source && a.value === b.value
    case 'variable': return b.tag === 'variable' && a.id === b.id
    case 'negative': return b.tag === 'negative' && same_expr(a.expr, b.expr)
    case 'plus': case 'minus': case 'multiply':
      return (b.tag === 'plus' || b.tag === 'minus' || b.tag === 'multiply') && same_expr(a.left, b.left) && same_expr(a.right, b.right)
    case 'divide': return b.tag === 'divide' && same_expr(a.numerator, b.numerator) && same_expr(a.denominator, b.denominator)
    case 'power': return b.tag === 'power' && same_expr(a.base, b.base) && same_expr(a.exponent, b.exponent)
    default: return false
  }
}

// ---------- clearing fractions ----------
// Clearing can enlarge a comparison without bound: each level of a nested
// fraction multiplies its size by about 1.6, and a sum of k ratios becomes a
// product of k denominators, which Z3 multiplies out. So the work is budgeted.
// A comparison whose cleared form would pass either limit is left as written,
// which is just as exact (the division guards are separate conjuncts); the
// usual input, which keeps the divisions, then decides.
const MAX_CLEARED_NODES = 50_000
const MAX_CLEARED_MONOMIALS = 1_000_000

// `nodes` is the size of the expression; `monos` and `deg` bound the number of
// terms and the degree of the polynomial it multiplies out to.
type Sized = { nodes: number, monos: number, deg: number }
// A denominator factor; its key is computed once.
type Factor = Sized & { e: RealExpr, key: string }
type Fraction = Sized & { n: RealExpr, d: Factor[] }
const expr_key = (e: RealExpr): string => JSON.stringify(e)
const factor_exprs = (fs: Factor[]): RealExpr[] => fs.map(f => f.e)
/** The size of `x` multiplied by every factor in `fs`. */
const times_size = (x: Sized, fs: Factor[]): Sized => {
  let { nodes, monos, deg } = x
  for (const f of fs) { nodes += f.nodes + 1; monos *= f.monos; deg += f.deg }
  return { nodes, monos, deg }
}
const key_counts = (fs: Factor[]): Map<string, number> => {
  const counts = new Map<string, number>()
  for (const f of fs) counts.set(f.key, (counts.get(f.key) ?? 0) + 1)
  return counts
}
const without = (all: Factor[], remove: Factor[]): Factor[] => {
  if (remove.length === 0) return all
  const drop = key_counts(remove), rest: Factor[] = []
  for (const x of all) {
    const left = drop.get(x.key) ?? 0
    if (left > 0) drop.set(x.key, left - 1)
    else rest.push(x)
  }
  return rest
}
const common = (a: Factor[], b: Factor[]): Factor[] => {
  if (a.length === 0 || b.length === 0) return []
  const available = key_counts(b), shared: Factor[] = []
  for (const x of a) {
    const left = available.get(x.key) ?? 0
    if (left > 0) { shared.push(x); available.set(x.key, left - 1) }
  }
  return shared
}
/** The number of monomials of degree <= deg in n_vars unknowns (capped). */
const monomial_count = (n_vars: number, deg: number): number => {
  let count = 1
  for (let i = 1, steps = Math.min(n_vars, deg); i <= steps && count <= 1e15; i++) count = count * (n_vars + deg - i + 1) / i
  return count
}
const MAX_CLEARED_POWER = 8
/** The expression as one fraction, or undefined when it has no such form within the size budget. */
const to_fraction = (e: RealExpr): Fraction | undefined => {
  const within = (f: Fraction): Fraction | undefined => f.nodes > MAX_CLEARED_NODES ? undefined : f
  switch (e.tag) {
    case 'literal': return { n: e, d: [], nodes: 1, monos: 1, deg: 0 }
    case 'variable': return { n: e, d: [], nodes: 1, monos: 1, deg: 1 }
    case 'state_variable_sum': return { n: e, d: [], nodes: 1, monos: Math.max(1, e.indices.length), deg: 1 }
    case 'negative': {
      const a = to_fraction(e.expr)
      return a && within({ ...a, n: { tag: 'negative', expr: a.n }, nodes: a.nodes + 1 })
    }
    case 'plus': case 'minus': {
      const a = to_fraction(e.left), b = to_fraction(e.right)
      if (!a || !b) return undefined
      const shared = common(a.d, b.d), da = without(a.d, shared), db = without(b.d, shared)
      const l = times_size(a, db), r = times_size(b, da)
      const size = { nodes: l.nodes + r.nodes + 1, monos: l.monos + r.monos, deg: Math.max(l.deg, r.deg) }
      if (size.nodes > MAX_CLEARED_NODES) return undefined
      return { n: { tag: e.tag, left: times(a.n, factor_exprs(db)), right: times(b.n, factor_exprs(da)) }, d: [...shared, ...da, ...db], ...size }
    }
    case 'multiply': {
      const a = to_fraction(e.left), b = to_fraction(e.right)
      return a && b ? within({ n: { tag: 'multiply', left: a.n, right: b.n }, d: [...a.d, ...b.d], nodes: a.nodes + b.nodes + 1, monos: a.monos * b.monos, deg: a.deg + b.deg }) : undefined
    }
    case 'divide': {
      const a = to_fraction(e.numerator), b = to_fraction(e.denominator)
      if (!a || !b) return undefined
      const shared = common(a.d, b.d), up = without(b.d, shared)
      const size = times_size(a, up)
      if (size.nodes > MAX_CLEARED_NODES) return undefined
      const below: Factor = { e: b.n, key: expr_key(b.n), nodes: b.nodes, monos: b.monos, deg: b.deg }
      return { n: times(a.n, factor_exprs(up)), d: [...without(a.d, shared), below], ...size }
    }
    case 'power': {
      const a = to_fraction(e.base)
      const k = integer_exponent(e.exponent)
      if (!a || !Number.isInteger(k) || Math.abs(k) > MAX_CLEARED_POWER) return undefined
      const size = Math.abs(k)
      if (size === 0) return { n: lit(1n), d: [], nodes: 1, monos: 1, deg: 0 }
      const raised: Sized = { nodes: size * a.nodes + size - 1, monos: a.monos ** size, deg: a.deg * size }
      if (raised.nodes > MAX_CLEARED_NODES || size * a.d.length > MAX_CLEARED_NODES) return undefined
      const n = product(Array.from({ length: size }, () => a.n))
      const d = Array.from({ length: size }, () => a.d).flat()
      if (k > 0) return { n, d, ...raised }
      const flipped = times_size({ nodes: 0, monos: 1, deg: 0 }, d)
      if (flipped.nodes > MAX_CLEARED_NODES) return undefined
      return { n: product(factor_exprs(d)), d: [{ e: n, key: expr_key(n), ...raised }], ...flipped, nodes: Math.max(1, flipped.nodes - 1) }
    }
    default: return undefined
  }
}

/**
 * Multiplies each comparison through by its denominators. `n_vars`, when
 * given, is the number of unknowns, which tightens the size estimate.
 */
const clear_fractions = (c: Constraint, is_nonneg_var: (id: string) => boolean = () => false, n_vars?: number): Constraint => map_constraint(c, e => e, node => {
  if (node.tag === 'negation' || node.tag === 'conjunction' || node.tag === 'disjunction' || node.tag === 'conditional' || node.tag === 'biconditional') return node
  const l = to_fraction(node.left), r = to_fraction(node.right)
  if (!l || !r || (l.d.length === 0 && r.d.length === 0)) return node
  const shared = common(l.d, r.d), dl = without(l.d, shared), dr = without(r.d, shared)
  const signed = (xs: Factor[]): Factor[] => xs.filter(x => !nonnegative_expr(x.e, is_nonneg_var))
  const unsigned = (xs: Factor[]): Factor[] => xs.filter(x => nonnegative_expr(x.e, is_nonneg_var))
  // Multiply both sides by each positive factor once and by every other factor squared.
  const by_left = [...unsigned(dr), ...signed(dr), ...signed(dr), ...signed(dl), ...signed(shared)]
  const by_right = [...unsigned(dl), ...signed(dl), ...signed(dl), ...signed(dr), ...signed(shared)]
  for (const side of [times_size(l, by_left), times_size(r, by_right)]) {
    const monos = n_vars === undefined ? side.monos : Math.min(side.monos, monomial_count(n_vars, side.deg))
    if (side.nodes > MAX_CLEARED_NODES || !(monos <= MAX_CLEARED_MONOMIALS)) return node
  }
  return { ...node, left: times(l.n, factor_exprs(by_left)), right: times(r.n, factor_exprs(by_right)) }
})

// ---------- term coordinates ----------
const MAX_STATES_FOR_TERMS = 64

const term_basis = (n: number, sets: number[][], term_name = (k: number): string => `t_${k}`, state_name: (i: number) => string = state_index_id) => {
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
  const rows: { vector: Q[], name: string | undefined }[] = []
  const everything = indicator(Array.from({ length: n }, (_, i) => i))
  independent(everything)
  rows.push({ vector: everything, name: undefined })
  let terms = 0
  for (const set of sets) {
    if (set.length <= 1 || set.length >= n) continue
    const vector = indicator(set)
    if (independent(vector)) rows.push({ vector, name: term_name(++terms) })
  }
  if (terms === 0) return undefined
  for (let i = 0; i < n && rows.length < n; i++) {
    const vector = indicator([i])
    if (independent(vector)) rows.push({ vector, name: state_name(i) })
  }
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
 * The SMT-LIB input of the given kind (`terms` or `terms_cleared`), or
 * undefined when it does not apply (no compound probability term, or > 64 states).
 */
export const solver_input = (tt: TruthTable, constraints: Constraint[], regular: boolean, kind: SolverInputKind): string | undefined => {
  const n = tt.n_states()
  if (n > MAX_STATES_FOR_TERMS) return undefined
  let guarded = translate(tt, constraints).map(guard_div0_conditions_in_constraint)
  if (kind === 'terms_cleared') guarded = guarded.map(c => clear_fractions(c, undefined, n + tt.variables.real.length))
  const basis = term_basis(n, state_sets(guarded))
  if (basis === undefined) return undefined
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

// ---------- structural reduction: clique tree + coarsest partition + zero propagation ----------
const eval_sentence = (get: (l: Letter) => boolean, s: Sentence): boolean => {
  switch (s.tag) {
    case 'value': return s.value
    case 'letter': return get(s)
    case 'negation': return !eval_sentence(get, s.sentence)
    case 'conjunction': return eval_sentence(get, s.left) && eval_sentence(get, s.right)
    case 'disjunction': return eval_sentence(get, s.left) || eval_sentence(get, s.right)
    case 'conditional': return !eval_sentence(get, s.left) || eval_sentence(get, s.right)
    case 'biconditional': return eval_sentence(get, s.left) === eval_sentence(get, s.right)
  }
}

const sentence_letters = (s: Sentence, out = new Set<string>()): Set<string> => {
  switch (s.tag) {
    case 'value': return out
    case 'letter': out.add(letter_string(s)); return out
    case 'negation': return sentence_letters(s.sentence, out)
    default: sentence_letters(s.left, out); return sentence_letters(s.right, out)
  }
}

const collect_pr_letter_sets = (constraints: Constraint[]): Set<string>[] => {
  const sets: Set<string>[] = []
  const visit_real = (e: RealExpr) => {
    switch (e.tag) {
      case 'probability': sets.push(sentence_letters(e.arg)); break
      case 'given_probability': {
        const s = sentence_letters(e.arg)
        sentence_letters(e.given, s)
        sets.push(s)
        break
      }
      case 'negative': visit_real(e.expr); break
      case 'power': visit_real(e.base); visit_real(e.exponent); break
      case 'divide': visit_real(e.numerator); visit_real(e.denominator); break
      case 'plus': case 'minus': case 'multiply': visit_real(e.left); visit_real(e.right); break
      default: break
    }
  }
  const visit_c = (c: Constraint) => {
    switch (c.tag) {
      case 'negation': visit_c(c.constraint); break
      case 'conjunction': case 'disjunction': case 'conditional': case 'biconditional':
        visit_c(c.left); visit_c(c.right); break
      default: visit_real(c.left); visit_real(c.right); break
    }
  }
  constraints.forEach(visit_c)
  return sets
}

type CliqueTree = {
  cliques: Letter[][]
  edges: Array<{ a: number, b: number, sep: Letter[] }>
}

const build_clique_tree = (all_letters: Letter[], constraints: Constraint[]): CliqueTree => {
  const n = all_letters.length
  if (n <= 1) return { cliques: [all_letters], edges: [] }

  const name_to_idx = new Map<string, number>()
  all_letters.forEach((l, i) => name_to_idx.set(letter_string(l), i))

  const adj: Set<number>[] = Array.from({ length: n }, () => new Set<number>())
  for (const lset of collect_pr_letter_sets(constraints)) {
    const idxs = [...lset].map(nm => name_to_idx.get(nm)).filter((x): x is number => x !== undefined)
    for (let i = 0; i < idxs.length; i++) {
      for (let j = i + 1; j < idxs.length; j++) {
        adj[idxs[i]].add(idxs[j])
        adj[idxs[j]].add(idxs[i])
      }
    }
  }

  // Min-fill triangulation to obtain maximal cliques.
  const rem = new Set<number>(Array.from({ length: n }, (_, i) => i))
  const work_adj = adj.map(s => new Set(s))
  const raw_cliques: Set<number>[] = []

  while (rem.size > 0) {
    let best_v = -1, best_fill = Infinity, best_deg = Infinity
    for (const v of rem) {
      const nbrs = [...work_adj[v]].filter(u => rem.has(u))
      let fill = 0
      for (let i = 0; i < nbrs.length; i++) {
        for (let j = i + 1; j < nbrs.length; j++) {
          if (!work_adj[nbrs[i]].has(nbrs[j])) fill++
        }
      }
      if (fill < best_fill || (fill === best_fill && nbrs.length < best_deg)) {
        best_fill = fill; best_deg = nbrs.length; best_v = v
      }
    }
    const nbrs = [...work_adj[best_v]].filter(u => rem.has(u))
    raw_cliques.push(new Set<number>([best_v, ...nbrs]))
    for (let i = 0; i < nbrs.length; i++) {
      for (let j = i + 1; j < nbrs.length; j++) {
        work_adj[nbrs[i]].add(nbrs[j])
        work_adj[nbrs[j]].add(nbrs[i])
      }
    }
    rem.delete(best_v)
  }

  const cliques_idx: number[][] = []
  for (const c of raw_cliques) {
    const c_sorted = [...c].sort((a, b) => a - b)
    const c_key = c_sorted.join(',')
    const is_sub = raw_cliques.some(other => {
      if (other === c || other.size < c.size) return false
      if (![...c].every(v => other.has(v))) return false
      if (other.size > c.size) return true
      return [...other].sort((a, b) => a - b).join(',') < c_key
    })
    if (!is_sub && !cliques_idx.some(prev => prev.join(',') === c_key)) {
      cliques_idx.push(c_sorted)
    }
  }

  // Maximum-weight spanning forest over cliques (weight = |separator|).
  const m = cliques_idx.length
  const cand_edges: Array<{ a: number, b: number, sep: number[] }> = []
  for (let i = 0; i < m; i++) {
    const si = new Set(cliques_idx[i])
    for (let j = i + 1; j < m; j++) {
      const sep = cliques_idx[j].filter(v => si.has(v))
      if (sep.length > 0) cand_edges.push({ a: i, b: j, sep })
    }
  }
  cand_edges.sort((x, y) => y.sep.length - x.sep.length)
  const parent = Array.from({ length: m }, (_, i) => i)
  const find = (x: number): number => parent[x] === x ? x : (parent[x] = find(parent[x]))
  const edges: Array<{ a: number, b: number, sep: Letter[] }> = []
  for (const e of cand_edges) {
    const ra = find(e.a), rb = find(e.b)
    if (ra !== rb) {
      parent[ra] = rb
      edges.push({ a: e.a, b: e.b, sep: e.sep.map(idx => all_letters[idx]) })
    }
  }

  return {
    cliques: cliques_idx.map(c => c.map(idx => all_letters[idx])),
    edges,
  }
}

// Homogeneity degree in state variables (undefined if inhomogeneous).
const homog_degree = (e: RealExpr, is_state_var: (id: string) => boolean): number | 'zero' | undefined => {
  switch (e.tag) {
    case 'literal': return is_lit(e, 0) ? 'zero' : 0
    case 'variable': return is_state_var(e.id) ? 1 : 0
    case 'negative': return homog_degree(e.expr, is_state_var)
    case 'plus': case 'minus': {
      const l = homog_degree(e.left, is_state_var), r = homog_degree(e.right, is_state_var)
      if (l === undefined || r === undefined) return undefined
      if (l === 'zero') return r
      if (r === 'zero') return l
      return l === r ? l : undefined
    }
    case 'multiply': {
      const l = homog_degree(e.left, is_state_var), r = homog_degree(e.right, is_state_var)
      if (l === undefined || r === undefined) return undefined
      if (l === 'zero' || r === 'zero') return 'zero'
      return l + r
    }
    case 'divide': {
      const l = homog_degree(e.numerator, is_state_var), r = homog_degree(e.denominator, is_state_var)
      if (l === undefined || r === undefined || r === 'zero') return undefined
      if (l === 'zero') return 'zero'
      return l - r
    }
    case 'power': {
      const b = homog_degree(e.base, is_state_var)
      const k = integer_exponent(e.exponent)
      if (b === undefined || !Number.isInteger(k)) return undefined
      if (k === 0) return 0
      if (b === 'zero') return k > 0 ? 'zero' : undefined
      return b * k
    }
    default: return undefined
  }
}

const constraint_is_homogeneous = (c: Constraint, is_state_var: (id: string) => boolean): boolean => {
  switch (c.tag) {
    case 'negation': return constraint_is_homogeneous(c.constraint, is_state_var)
    case 'conjunction': case 'disjunction': case 'conditional': case 'biconditional':
      return constraint_is_homogeneous(c.left, is_state_var) && constraint_is_homogeneous(c.right, is_state_var)
    default: {
      const l = homog_degree(c.left, is_state_var), r = homog_degree(c.right, is_state_var)
      if (l === undefined || r === undefined) return false
      if (l === 'zero' || r === 'zero') return true
      return l === r
    }
  }
}

// Strict SMT-LIB2 QF_LRA check: in QF_LRA, multiplication is only permitted
// when one factor is a syntactic numeric constant (literal, negation, or
// literal/literal quotient), and division only by a nonzero numeric constant.
const is_lra_const = (e: RealExpr): boolean => {
  switch (e.tag) {
    case 'literal': return true
    case 'negative': return is_lra_const(e.expr)
    case 'divide': return is_lra_const(e.numerator) && e.denominator.tag === 'literal' && lit_positive(e.denominator)
    default: return false
  }
}

const poly_degree = (e: RealExpr): number | undefined => {
  switch (e.tag) {
    case 'literal': return 0
    case 'variable': return 1
    case 'negative': return poly_degree(e.expr)
    case 'plus': case 'minus': {
      const l = poly_degree(e.left), r = poly_degree(e.right)
      return l === undefined || r === undefined ? undefined : Math.max(l, r)
    }
    case 'multiply': {
      const l = poly_degree(e.left), r = poly_degree(e.right)
      if (l === undefined || r === undefined || l + r > 1) return undefined
      // SMT-LIB2 QF_LRA requires the constant side of `*` to be a syntactic constant.
      if (l === 0 && !is_lra_const(e.left)) return undefined
      if (r === 0 && !is_lra_const(e.right)) return undefined
      return l + r
    }
    case 'divide': {
      const l = poly_degree(e.numerator)
      return l !== undefined && is_lra_const(e.denominator) && !is_lit(e.denominator, 0) ? l : undefined
    }
    case 'power': {
      const b = poly_degree(e.base)
      const k = integer_exponent(e.exponent)
      if (b === undefined || !Number.isInteger(k) || k < 0) return undefined
      return b * k <= 1 ? b * k : undefined
    }
    default: return undefined
  }
}

const constraint_is_linear = (c: Constraint): boolean => {
  switch (c.tag) {
    case 'negation': return constraint_is_linear(c.constraint)
    case 'conjunction': case 'disjunction': case 'conditional': case 'biconditional':
      return constraint_is_linear(c.left) && constraint_is_linear(c.right)
    default: {
      const l = poly_degree(c.left), r = poly_degree(c.right)
      return l !== undefined && r !== undefined && l <= 1 && r <= 1
    }
  }
}

// Sound constant folding: 0/d -> 0 and d/d -> 1 only when d is strictly positive (never 0).
const simplify_real = (e: RealExpr, positive_vars: ReadonlySet<string>): RealExpr => {
  switch (e.tag) {
    case 'literal': case 'variable': return e
    case 'negative': {
      const inner = simplify_real(e.expr, positive_vars)
      if (is_lit(inner, 0)) return lit_num(0)
      if (inner.tag === 'negative') return inner.expr
      return { tag: 'negative', expr: inner }
    }
    case 'plus': {
      const l = simplify_real(e.left, positive_vars), r = simplify_real(e.right, positive_vars)
      if (is_lit(l, 0)) return r
      if (is_lit(r, 0)) return l
      return { tag: 'plus', left: l, right: r }
    }
    case 'minus': {
      const l = simplify_real(e.left, positive_vars), r = simplify_real(e.right, positive_vars)
      if (is_lit(r, 0)) return l
      if (is_lit(l, 0)) return simplify_real({ tag: 'negative', expr: r }, positive_vars)
      if (same_expr(l, r)) return lit_num(0)
      return { tag: 'minus', left: l, right: r }
    }
    case 'multiply': {
      const l = simplify_real(e.left, positive_vars), r = simplify_real(e.right, positive_vars)
      if (is_lit(l, 0) || is_lit(r, 0)) return lit_num(0)
      if (is_lit(l, 1)) return r
      if (is_lit(r, 1)) return l
      return { tag: 'multiply', left: l, right: r }
    }
    case 'divide': {
      const n = simplify_real(e.numerator, positive_vars), d = simplify_real(e.denominator, positive_vars)
      if (is_lit(d, 1)) return n
      if (strictly_positive_expr(d, positive_vars)) {
        if (is_lit(n, 0)) return lit_num(0)
        if (same_expr(n, d)) return lit_num(1)
        if (n.tag === 'negative' && same_expr(n.expr, d)) return { tag: 'negative', expr: lit_num(1) }
      }
      return { tag: 'divide', numerator: n, denominator: d }
    }
    case 'power': {
      const b = simplify_real(e.base, positive_vars)
      if (e.exponent.tag === 'literal') {
        if (is_lit(e.exponent, 0)) return lit_num(1)
        if (is_lit(e.exponent, 1)) return b
        if (is_lit(b, 0) && lit_positive(e.exponent)) return lit_num(0)
        if (is_lit(b, 1)) return lit_num(1)
      }
      return { ...e, base: b }
    }
    default: return e
  }
}

// Every pass of the reduction costs about (buckets x probability terms). Past
// this size the optional passes (unused-bucket zeroing, projective scaling,
// the sum-sign case split) are skipped, so that planning a problem on a large
// table costs about as much as writing its usual input.
const MAX_REDUCTION_WORK = 200_000

type ReducedEncoding = {
  clique_count: number
  bucket_count: number
  active_count: number
  original_states: number
  zeroed_count: number
  instant_unsat: boolean
  is_linear: boolean
  /** Buckets times probability terms: what one pass over the constraints costs. */
  work: number
  // Each text is built when first asked for; not every plan uses both.
  smt_base: () => string
  smt_cleared: () => string
  smt_linear?: () => string
  lift_standard: ModelLift
  /** Term-coordinate input on the reduced problem, when it has one. */
  smt_terms: (kind: SolverInputKind, strict: boolean) => string | undefined
  lift_terms: ModelLift
  smt_proj?: string
  lift_proj?: ModelLift
}

const build_reduced = (tt: TruthTable, constraints: Constraint[], regular: boolean): ReducedEncoding => {
  const all_letters = [...tt.letters()]
  const tree = build_clique_tree(all_letters, constraints)
  const clique_letter_sets = tree.cliques.map(c => new Set(c.map(letter_string)))

  const find_clique = (s: Sentence): number => {
    const ls = sentence_letters(s)
    for (let i = 0; i < clique_letter_sets.length; i++) {
      if ([...ls].every(nm => clique_letter_sets[i].has(nm))) return i
    }
    throw new Error('Sentence letters not contained in any clique.')
  }

  const clique_events: Sentence[][] = tree.cliques.map(() => [])
  const add_event = (ci: number, s: Sentence) => clique_events[ci].push(s)
  for (const e of tree.edges) {
    for (const l of e.sep) {
      add_event(e.a, l)
      add_event(e.b, l)
    }
  }
  let n_terms = 0
  const collect_ev_real = (e: RealExpr) => {
    switch (e.tag) {
      case 'probability': n_terms++; add_event(find_clique(e.arg), e.arg); break
      case 'given_probability': {
        n_terms++
        const ci = find_clique({ tag: 'conjunction', left: e.arg, right: e.given })
        add_event(ci, { tag: 'conjunction', left: e.arg, right: e.given })
        add_event(ci, e.given)
        break
      }
      case 'negative': collect_ev_real(e.expr); break
      case 'power': collect_ev_real(e.base); collect_ev_real(e.exponent); break
      case 'divide': collect_ev_real(e.numerator); collect_ev_real(e.denominator); break
      case 'plus': case 'minus': case 'multiply': collect_ev_real(e.left); collect_ev_real(e.right); break
      default: break
    }
  }
  const collect_ev_c = (c: Constraint) => {
    switch (c.tag) {
      case 'negation': collect_ev_c(c.constraint); break
      case 'conjunction': case 'disjunction': case 'conditional': case 'biconditional':
        collect_ev_c(c.left); collect_ev_c(c.right); break
      default: collect_ev_real(c.left); collect_ev_real(c.right); break
    }
  }
  constraints.forEach(collect_ev_c)

  // Build coarsest distinguishing partition (buckets) per clique.
  type CliqueInfo = {
    letters: Letter[]
    n_states: number
    buckets: number[][]
    local_state_to_bucket: number[]
    orig_state_to_bucket: number[]
    var_names: string[]
    position: Map<string, number>
  }
  const n_orig = tt.n_states()
  const clique_infos: CliqueInfo[] = tree.cliques.map((letters, ci) => {
    const k = letters.length
    const n_states = 1 << k
    const evs = clique_events[ci]
    const position = new Map(letters.map((l, i) => [letter_string(l), i]))
    // Split the states by one event at a time, stopping once every state is
    // on its own (later events cannot split further). `part[s]` names the
    // part of state s so far.
    const part = new Array<number>(n_states).fill(0)
    let parts = 1
    for (const ev of evs) {
      if (parts === n_states) break
      const renumbered = new Map<number, number>()
      for (let s = 0; s < n_states; s++) {
        const get_val = (l: Letter): boolean => ((s >> (k - 1 - position.get(letter_string(l))!)) & 1) === 0
        const split = part[s] * 2 + (eval_sentence(get_val, ev) ? 1 : 0)
        let id = renumbered.get(split)
        if (id === undefined) renumbered.set(split, id = renumbered.size)
        part[s] = id
      }
      parts = renumbered.size
    }
    // Buckets are numbered in the order of their first state.
    const bucket_of_part = new Map<number, number>()
    const buckets: number[][] = []
    const local_state_to_bucket: number[] = new Array<number>(n_states)
    for (let s = 0; s < n_states; s++) {
      let bi = bucket_of_part.get(part[s])
      if (bi === undefined) {
        bi = buckets.length
        bucket_of_part.set(part[s], bi)
        buckets.push([])
      }
      buckets[bi].push(s)
      local_state_to_bucket[s] = bi
    }
    const orig_state_to_bucket: number[] = new Array<number>(n_orig)
    for (let oi = 0; oi < n_orig; oi++) {
      let local_s = 0
      for (let bit = 0; bit < k; bit++) {
        // Same convention as TruthTable: 0 bit = true, 1 bit = false.
        if (!tt.letter_value_from_index(letters[bit], oi)) local_s |= (1 << (k - 1 - bit))
      }
      orig_state_to_bucket[oi] = local_state_to_bucket[local_s]
    }
    const var_names = buckets.map((_, bi) => `@b_${ci}_${bi}`)
    return { letters, n_states, buckets, local_state_to_bucket, orig_state_to_bucket, var_names, position }
  })

  // The same few sentences are looked up in every pass below, and each lookup
  // walks the clique's whole table, so the answers are kept.
  const bucket_cache = new Map<string, number[]>()
  const sentence_to_buckets = (ci: number, s: Sentence): number[] => {
    const cache_key = `${ci}:${JSON.stringify(s)}`
    const known = bucket_cache.get(cache_key)
    if (known !== undefined) return known
    const info = clique_infos[ci]
    const k = info.letters.length
    const hit = new Set<number>()
    for (let st = 0; st < info.n_states; st++) {
      const get_val = (l: Letter): boolean => ((st >> (k - 1 - info.position.get(letter_string(l))!)) & 1) === 0
      if (eval_sentence(get_val, s)) hit.add(info.local_state_to_bucket[st])
    }
    const found = [...hit].sort((a, b) => a - b)
    bucket_cache.set(cache_key, found)
    return found
  }

  // Zero-state propagation from top-level asserted conjunctions only.
  const zero_buckets = new Set<string>()
  const positive_buckets = new Set<string>()
  const all_bucket_vars: string[] = []
  clique_infos.forEach(info => info.var_names.forEach(v => all_bucket_vars.push(v)))
  if (regular) all_bucket_vars.forEach(v => positive_buckets.add(v))

  const extract_top_level = (c: Constraint): Constraint[] =>
    c.tag === 'conjunction' ? [...extract_top_level(c.left), ...extract_top_level(c.right)] : [c]
  const top_level = constraints.flatMap(extract_top_level)

  const mark_zero_one = (e: RealExpr, val: number) => {
    if (e.tag === 'probability') {
      const ci = find_clique(e.arg)
      const bs = sentence_to_buckets(ci, e.arg)
      if (val === 0) bs.forEach(bi => zero_buckets.add(clique_infos[ci].var_names[bi]))
      if (val === 1) {
        const hit = new Set(bs)
        clique_infos[ci].var_names.forEach((v, bi) => { if (!hit.has(bi)) zero_buckets.add(v) })
      }
    } else if (e.tag === 'given_probability') {
      const ci = find_clique({ tag: 'conjunction', left: e.arg, right: e.given })
      if (val === 0) {
        const bs = sentence_to_buckets(ci, { tag: 'conjunction', left: e.arg, right: e.given })
        bs.forEach(bi => zero_buckets.add(clique_infos[ci].var_names[bi]))
      } else if (val === 1) {
        const bs = sentence_to_buckets(ci, { tag: 'conjunction', left: { tag: 'negation', sentence: e.arg }, right: e.given })
        bs.forEach(bi => zero_buckets.add(clique_infos[ci].var_names[bi]))
      }
    }
  }

  for (const c of top_level) {
    if (c.tag === 'equal') {
      if (is_lit(c.right, 0)) mark_zero_one(c.left, 0)
      if (is_lit(c.right, 1)) mark_zero_one(c.left, 1)
      if (is_lit(c.left, 0)) mark_zero_one(c.right, 0)
      if (is_lit(c.left, 1)) mark_zero_one(c.right, 1)
    } else if (c.tag === 'less_than_or_equal') {
      if (is_lit(c.right, 0)) mark_zero_one(c.left, 0)
      if (is_lit(c.left, 1)) mark_zero_one(c.right, 1)
    } else if (c.tag === 'greater_than_or_equal') {
      if (is_lit(c.right, 1)) mark_zero_one(c.left, 1)
      if (is_lit(c.left, 0)) mark_zero_one(c.right, 0)
    } else if (c.tag === 'greater_than') {
      if (is_lit(c.right, 0) && c.left.tag === 'probability') {
        const ci = find_clique(c.left.arg)
        const bs = sentence_to_buckets(ci, c.left.arg)
        if (bs.length === 1) positive_buckets.add(clique_infos[ci].var_names[bs[0]])
      }
    } else if (c.tag === 'less_than') {
      if (is_lit(c.left, 0) && c.right.tag === 'probability') {
        const ci = find_clique(c.right.arg)
        const bs = sentence_to_buckets(ci, c.right.arg)
        if (bs.length === 1) positive_buckets.add(clique_infos[ci].var_names[bs[0]])
      }
    }
  }

  // Propagate forced zeros across junction-tree separators.
  let changed = true
  while (changed) {
    changed = false
    for (const e of tree.edges) {
      const m = e.sep.length
      for (let mask = 0; mask < (1 << m); mask++) {
        let sep_sent: Sentence = { tag: 'value', value: true }
        for (let bit = 0; bit < m; bit++) {
          const lit_s: Sentence = ((mask >> (m - 1 - bit)) & 1) === 0 ? e.sep[bit] : { tag: 'negation', sentence: e.sep[bit] }
          sep_sent = bit === 0 ? lit_s : { tag: 'conjunction', left: sep_sent, right: lit_s }
        }
        const ba = sentence_to_buckets(e.a, sep_sent).map(bi => clique_infos[e.a].var_names[bi])
        const bb = sentence_to_buckets(e.b, sep_sent).map(bi => clique_infos[e.b].var_names[bi])
        if (ba.every(v => zero_buckets.has(v))) {
          for (const v of bb) if (!zero_buckets.has(v)) { zero_buckets.add(v); changed = true }
        }
        if (bb.every(v => zero_buckets.has(v))) {
          for (const v of ba) if (!zero_buckets.has(v)) { zero_buckets.add(v); changed = true }
        }
      }
    }
  }

  let instant_unsat = false
  for (const v of zero_buckets) {
    if (positive_buckets.has(v)) instant_unsat = true
  }
  for (const info of clique_infos) {
    if (info.var_names.every(v => zero_buckets.has(v))) instant_unsat = true
  }

  const is_state_var = (id: string) => id.startsWith('@b_')
  const n_unknowns = all_bucket_vars.length + tt.variables.real.length

  const sum_vars = (vars: string[]): RealExpr => {
    const live = vars.filter(v => !zero_buckets.has(v))
    if (live.length === 0) return lit_num(0)
    return balanced_sum(live.map<RealExpr>(v => ({ tag: 'variable', id: v })))
  }

  // `total` writes the sum of a set of bucket variables (sum_vars, or a
  // placeholder for it in the term-coordinate inputs).
  const trans_real = (e: RealExpr, collapse_full_clique: boolean, total: (vars: string[]) => RealExpr = sum_vars): RealExpr => {
    switch (e.tag) {
      case 'literal': case 'variable': return e
      case 'probability': {
        const ci = find_clique(e.arg)
        const bs = sentence_to_buckets(ci, e.arg)
        const vars = bs.map(bi => clique_infos[ci].var_names[bi])
        if (collapse_full_clique) {
          const live_in_clique = clique_infos[ci].var_names.filter(v => !zero_buckets.has(v))
          const hit = new Set(vars)
          if (live_in_clique.length > 0 && live_in_clique.every(v => hit.has(v))) return lit_num(1)
        }
        return total(vars)
      }
      case 'given_probability': {
        const ci = find_clique({ tag: 'conjunction', left: e.arg, right: e.given })
        const num_vars = sentence_to_buckets(ci, { tag: 'conjunction', left: e.arg, right: e.given }).map(bi => clique_infos[ci].var_names[bi])
        const den_vars = sentence_to_buckets(ci, e.given).map(bi => clique_infos[ci].var_names[bi])
        if (collapse_full_clique) {
          const live_in_clique = clique_infos[ci].var_names.filter(v => !zero_buckets.has(v))
          const hit = new Set(den_vars)
          if (live_in_clique.length > 0 && live_in_clique.every(v => hit.has(v))) return total(num_vars)
        }
        return { tag: 'divide', numerator: total(num_vars), denominator: total(den_vars) }
      }
      case 'negative': return { tag: 'negative', expr: trans_real(e.expr, collapse_full_clique, total) }
      case 'plus': case 'minus': case 'multiply':
        return { tag: e.tag, left: trans_real(e.left, collapse_full_clique, total), right: trans_real(e.right, collapse_full_clique, total) }
      case 'divide': return { tag: 'divide', numerator: trans_real(e.numerator, collapse_full_clique, total), denominator: trans_real(e.denominator, collapse_full_clique, total) }
      case 'power': return { tag: 'power', base: trans_real(e.base, collapse_full_clique, total), exponent: trans_real(e.exponent, collapse_full_clique, total) }
      default: return e
    }
  }

  const guarded_orig = constraints.map(guard_div0_conditions_in_constraint)

  // Exact unused-bucket zeroing for non-regular strictly homogeneous single-clique
  // problems (e.g., all constraints conditioned on K so ~K is unused): when a
  // top-level atomic conditional probability guarantees positive mass on the used
  // buckets U, rescaling U to sum to 1 and setting unused buckets W = 0 is an exact
  // equivalence for both SAT and UNSAT.
  const work = all_bucket_vars.length * Math.max(1, n_terms)
  const large = work > MAX_REDUCTION_WORK
  if (!large && !regular && !instant_unsat && clique_infos.length === 1) {
    const expr_has_given = (e: RealExpr): boolean => {
      switch (e.tag) {
        case 'given_probability': return true
        case 'negative': return expr_has_given(e.expr)
        case 'plus': case 'minus': case 'multiply': return expr_has_given(e.left) || expr_has_given(e.right)
        case 'divide': return expr_has_given(e.numerator) || expr_has_given(e.denominator)
        case 'power': return expr_has_given(e.base) || expr_has_given(e.exponent)
        default: return false
      }
    }
    const has_top_level_atomic_given = top_level.some(c =>
      c.tag !== 'negation' && c.tag !== 'conjunction' && c.tag !== 'disjunction' &&
      c.tag !== 'conditional' && c.tag !== 'biconditional' &&
      (expr_has_given(c.left) || expr_has_given(c.right))
    )
    if (has_top_level_atomic_given) {
      const pre_h = guarded_orig.map(c => map_constraint(map_constraint(c, e => trans_real(e, false)), e => simplify_real(e, positive_buckets)))
      const pre_cleared = pre_h.map(c => map_constraint(clear_fractions(c, is_state_var, n_unknowns), e => simplify_real(e, positive_buckets)))
      if (pre_cleared.every(c => constraint_is_homogeneous(c, is_state_var))) {
        const used_vars = new Set<string>()
        const collect_used = (e: RealExpr) => {
          if (e.tag === 'variable' && is_state_var(e.id)) used_vars.add(e.id)
          else if (e.tag === 'negative') collect_used(e.expr)
          else if (e.tag === 'plus' || e.tag === 'minus' || e.tag === 'multiply') { collect_used(e.left); collect_used(e.right) }
          else if (e.tag === 'divide') { collect_used(e.numerator); collect_used(e.denominator) }
          else if (e.tag === 'power') { collect_used(e.base); collect_used(e.exponent) }
        }
        pre_h.forEach(c => map_constraint(c, e => { collect_used(e); return e }))
        if (used_vars.size > 0) {
          const unused = all_bucket_vars.filter(v => !zero_buckets.has(v) && !used_vars.has(v))
          if (unused.length > 0 && unused.every(v => !positive_buckets.has(v))) {
            unused.forEach(v => zero_buckets.add(v))
          }
        }
      }
    }
  }

  const active_vars = all_bucket_vars.filter(v => !zero_buckets.has(v))
  // Each of these is one pass over every constraint and every bucket, so each
  // is made when first needed.
  const once = <T>(build: () => T): (() => T) => {
    let made: { value: T } | undefined
    return () => (made ??= { value: build() }).value
  }
  const translated_cs = once(() => guarded_orig.map(c => map_constraint(map_constraint(c, e => trans_real(e, true)), e => simplify_real(e, positive_buckets))))
  const cleared_cs = once(() => translated_cs().map(c => map_constraint(clear_fractions(c, is_state_var, n_unknowns), e => simplify_real(e, positive_buckets))))

  // Separator consistency equalities and lift metadata.
  const sep_eqs: Constraint[] = []
  const lift_separators: Array<{ clique_a: number, state_to_sep_id: number[], sep_buckets: number[][] }> = []
  for (const e of tree.edges) {
    const m = e.sep.length
    const n_sep = 1 << m
    const sep_buckets: number[][] = []
    for (let mask = 0; mask < n_sep; mask++) {
      let sep_sent: Sentence = { tag: 'value', value: true }
      for (let bit = 0; bit < m; bit++) {
        const lit_s: Sentence = ((mask >> (m - 1 - bit)) & 1) === 0 ? e.sep[bit] : { tag: 'negation', sentence: e.sep[bit] }
        sep_sent = bit === 0 ? lit_s : { tag: 'conjunction', left: sep_sent, right: lit_s }
      }
      const ba_idx = sentence_to_buckets(e.a, sep_sent)
      sep_buckets.push(ba_idx)
      if (mask < n_sep - 1) {
        const va = ba_idx.map(bi => clique_infos[e.a].var_names[bi])
        const vb = sentence_to_buckets(e.b, sep_sent).map(bi => clique_infos[e.b].var_names[bi])
        sep_eqs.push({ tag: 'equal', left: sum_vars(va), right: sum_vars(vb) })
      }
    }
    const state_to_sep_id: number[] = new Array<number>(n_orig)
    for (let oi = 0; oi < n_orig; oi++) {
      let sid = 0
      for (let bit = 0; bit < m; bit++) {
        if (!tt.letter_value_from_index(e.sep[bit], oi)) sid |= (1 << (m - 1 - bit))
      }
      state_to_sep_id[oi] = sid
    }
    lift_separators.push({ clique_a: e.a, state_to_sep_id, sep_buckets })
  }

  const emit_c = (c: Constraint): string => s_to_string(constraint_to_smtlib(c), false).split(real_variable_id('@')).join('')

  // Eliminate the last active variable in each clique via 1 - sum(others).
  const subst = new Map<string, RealExpr>()
  const kept_vars: string[] = []
  const axiom_cs: Constraint[] = []
  const lift_cliques_std: Array<{ state_to_bucket: number[], bucket_sizes: number[], bucket_exprs: ReducedBucketExpr[] }> = []

  for (const info of clique_infos) {
    const live = info.var_names.filter(v => !zero_buckets.has(v))
    const elim = live.length > 0 ? live[live.length - 1] : undefined
    const others = live.slice(0, -1)
    if (elim !== undefined) {
      const redef: RealExpr = others.length === 0 ? lit_num(1) : { tag: 'minus', left: lit_num(1), right: sum_vars(others) }
      subst.set(elim, redef)
      for (const v of others) {
        kept_vars.push(v)
        axiom_cs.push({ tag: regular ? 'greater_than' : 'greater_than_or_equal', left: { tag: 'variable', id: v }, right: lit_num(0) })
      }
      axiom_cs.push({ tag: regular ? 'greater_than' : 'greater_than_or_equal', left: redef, right: lit_num(0) })
    }
    const bucket_exprs: ReducedBucketExpr[] = info.var_names.map(v => {
      if (zero_buckets.has(v)) return { kind: 'zero' }
      if (v === elim) return others.length === 0 ? { kind: 'one' } : { kind: 'elim', others: others.map(o => o.slice(1)) }
      return { kind: 'var', name: v.slice(1) }
    })
    lift_cliques_std.push({
      state_to_bucket: info.orig_state_to_bucket,
      bucket_sizes: info.buckets.map(b => b.length),
      bucket_exprs,
    })
  }

  const apply_subst = (e: RealExpr): RealExpr => {
    if (e.tag === 'variable' && subst.has(e.id)) return subst.get(e.id)!
    switch (e.tag) {
      case 'negative': return { tag: 'negative', expr: apply_subst(e.expr) }
      case 'plus': case 'minus': case 'multiply': return { tag: e.tag, left: apply_subst(e.left), right: apply_subst(e.right) }
      case 'divide': return { tag: 'divide', numerator: apply_subst(e.numerator), denominator: apply_subst(e.denominator) }
      case 'power': return { tag: 'power', base: apply_subst(e.base), exponent: apply_subst(e.exponent) }
      default: return e
    }
  }

  const build_smt = (logic: string, cs: Constraint[]): string => {
    const lines: string[] = [`(set-logic ${logic})`]
    for (const id of tt.variables.real) lines.push(`(declare-const ${real_variable_id(id)} Real)`)
    for (const v of kept_vars) lines.push(`(declare-const ${v.slice(1)} Real)`)
    for (const ax of axiom_cs) lines.push(`(assert ${emit_c(ax)})`)
    for (const eq of sep_eqs) lines.push(`(assert ${emit_c(map_constraint(eq, e => simplify_real(apply_subst(e), positive_buckets)))})`)
    for (const c of cs) lines.push(`(assert ${emit_c(map_constraint(c, e => simplify_real(apply_subst(e), positive_buckets)))})`)
    return lines.join('\n')
  }

  // On a large table, first test the shape of the constraints with one unknown
  // standing for each probability. Only if that shape is linear are the real
  // sums written out and tested; otherwise the problem goes to the nonlinear
  // plan, which is always exact.
  const linear_shape = (): boolean => {
    const stand_ins = new Map<string, RealExpr>()
    const stand_in = (s: Sentence): RealExpr => {
      const key = JSON.stringify(s)
      let unknown = stand_ins.get(key)
      if (unknown === undefined) stand_ins.set(key, unknown = { tag: 'variable', id: `@p_${stand_ins.size}` })
      return unknown
    }
    const shape = (e: RealExpr): RealExpr => {
      switch (e.tag) {
        case 'probability': return stand_in(e.arg)
        case 'given_probability': return { tag: 'divide', numerator: stand_in({ tag: 'conjunction', left: e.arg, right: e.given }), denominator: stand_in(e.given) }
        case 'negative': return { tag: 'negative', expr: shape(e.expr) }
        case 'plus': case 'minus': case 'multiply': return { tag: e.tag, left: shape(e.left), right: shape(e.right) }
        case 'divide': return { tag: 'divide', numerator: shape(e.numerator), denominator: shape(e.denominator) }
        case 'power': return { tag: 'power', base: shape(e.base), exponent: e.exponent }
        default: return e
      }
    }
    return guarded_orig.every(c => constraint_is_linear(clear_fractions(map_constraint(c, shape), id => id.startsWith('@p_'))))
  }
  const is_linear = (!large || linear_shape()) && cleared_cs().every(constraint_is_linear) && sep_eqs.every(constraint_is_linear)
  const smt_base = once(() => build_smt('QF_NRA', translated_cs()))
  const smt_cleared = once(() => build_smt('QF_NRA', cleared_cs()))
  // The linear input is the cleared input under another logic name.
  const smt_linear = is_linear ? once(() => build_smt('QF_LRA', cleared_cs())) : undefined
  const lift_standard: ModelLift = {
    kind: 'reduced',
    cliques: lift_cliques_std,
    projective: false,
    separators: lift_separators,
  }

  // Term coordinates on the reduced problem, as solver_input makes them on the
  // whole table: within each clique, every probability term that is a sum of
  // two or more buckets becomes an unknown of its own. A letter that the other
  // constraints never mention then leaves these inputs as they were, where the
  // whole-table input doubles in size and is not made at all past 64 states.
  // `strict` asks for every live bucket to be positive.
  const bucket_index = new Map(all_bucket_vars.map((v, i) => [v, i]))
  const bucket_clique: number[] = []
  clique_infos.forEach((info, ci) => info.var_names.forEach(() => bucket_clique.push(ci)))
  const smt_terms = (kind: SolverInputKind, strict: boolean): string | undefined => {
    const live = clique_infos.map(info => info.var_names.filter(v => !zero_buckets.has(v)))
    if (live.some(vs => vs.length > MAX_STATES_FOR_TERMS)) return undefined
    const as_set = (vars: string[]): RealExpr => {
      const kept = vars.filter(v => !zero_buckets.has(v))
      return kept.length === 0 ? lit_num(0) : { tag: 'state_variable_sum', indices: kept.map(v => bucket_index.get(v)!) }
    }
    let cs = guarded_orig.map(c => map_constraint(map_constraint(c, e => trans_real(e, true, as_set)), e => simplify_real(e, positive_buckets)))
    if (kind === 'terms_cleared') cs = cs.map(c => clear_fractions(c, undefined, n_unknowns))
    const sets = state_sets(cs)
    // Bucket index -> its place among the live buckets of its clique.
    const place = new Map<number, number>()
    live.forEach(vs => vs.forEach((v, i) => place.set(bucket_index.get(v)!, i)))
    const bases = live.map((vs, ci) => vs.length < 2 ? undefined : term_basis(
      vs.length,
      sets.filter(set => bucket_clique[set[0]] === ci).map(set => set.map(i => place.get(i)!)),
      k => `t_${ci}_${k}`,
      i => vs[i].slice(1),
    ))
    if (bases.every(basis => basis === undefined)) return undefined
    const bucket = (v: string): RealExpr => ({ tag: 'variable', id: v })
    const lines: string[] = ['(set-logic QF_NRA)']
    for (const id of tt.variables.real) lines.push(`(declare-const ${real_variable_id(id)} Real)`)
    live.forEach((vs, ci) => {
      for (const v of vs) lines.push(`(declare-const ${v.slice(1)} Real)`)
      for (let k = 1; k <= (bases[ci]?.terms ?? 0); k++) lines.push(`(declare-const t_${ci}_${k} Real)`)
    })
    live.forEach((vs, ci) => {
      const basis = bases[ci]
      if (basis === undefined) {
        // No compound term in this clique: its buckets as they are, summing to 1.
        if (vs.length > 0) lines.push(`(assert ${emit_c({ tag: 'equal', left: sum_vars(vs), right: lit_num(1) })})`)
      } else {
        const coordinates = new Set(basis.names)
        vs.forEach((v, i) => {
          if (!coordinates.has(v.slice(1))) lines.push(`(assert ${emit_c({ tag: 'equal', left: bucket(v), right: basis.affine([i]) })})`)
        })
      }
      for (const v of vs) lines.push(`(assert ${emit_c({ tag: strict ? 'greater_than' : 'greater_than_or_equal', left: bucket(v), right: lit_num(0) })})`)
    })
    for (const eq of sep_eqs) lines.push(`(assert ${emit_c(eq)})`)
    const spell = (svs: StateSum): RealExpr => {
      const basis = bases[bucket_clique[svs.indices[0]]]
      return basis === undefined ? sum_vars(svs.indices.map(i => all_bucket_vars[i])) : basis.affine(svs.indices.map(i => place.get(i)!))
    }
    for (const c of cs) lines.push(`(assert ${emit_c(map_constraint(c, e => map_real(e, spell)))})`)
    return lines.join('\n')
  }
  const lift_terms: ModelLift = {
    kind: 'reduced',
    cliques: clique_infos.map(info => ({
      state_to_bucket: info.orig_state_to_bucket,
      bucket_sizes: info.buckets.map(b => b.length),
      bucket_exprs: info.var_names.map((v): ReducedBucketExpr => zero_buckets.has(v) ? { kind: 'zero' } : { kind: 'var', name: v.slice(1) }),
    })),
    projective: false,
    separators: lift_separators,
  }

  // Projective scaling for single-clique problems with a known positive bucket:
  // (a) Strictly homogeneous constraints: fix one positive bucket to 1,
  //     eliminating one variable and avoiding the `1 - sum(...)` substitution.
  // (b) Generalized projective scaling (when conditional probabilities appear
  //     alongside unconditional ones like Pr(A&B&C) <= Pr(A)*Pr(B)*Pr(C)):
  //     translate Pr(X) -> sum(X) / sum(active_vars), making the system homogeneous.
  let smt_proj: string | undefined
  let lift_proj: ModelLift | undefined
  if (!large && clique_infos.length === 1 && active_vars.length > 1) {
    const pos_live = active_vars.find(v => positive_buckets.has(v))
    if (pos_live !== undefined) {
      const h_cs = guarded_orig.map(c => map_constraint(map_constraint(c, e => trans_real(e, false)), e => simplify_real(e, positive_buckets)))
      const h_cleared = h_cs.map(c => map_constraint(clear_fractions(c, is_state_var, n_unknowns), e => simplify_real(e, positive_buckets)))
      const strictly_homog = h_cleared.every(c => constraint_is_homogeneous(c, is_state_var))

      let proj_cleared: Constraint[] | undefined = strictly_homog ? h_cleared : undefined
      if (proj_cleared === undefined && active_vars.length <= 32) {
        const total_sum = sum_vars(active_vars)
        const trans_gen_proj = (e: RealExpr): RealExpr => {
          switch (e.tag) {
            case 'literal': case 'variable': return e
            case 'probability': {
              const ci = find_clique(e.arg)
              const bs = sentence_to_buckets(ci, e.arg)
              const vars = bs.map(bi => clique_infos[ci].var_names[bi])
              return { tag: 'divide', numerator: sum_vars(vars), denominator: total_sum }
            }
            case 'given_probability': {
              const ci = find_clique({ tag: 'conjunction', left: e.arg, right: e.given })
              const num_vars = sentence_to_buckets(ci, { tag: 'conjunction', left: e.arg, right: e.given }).map(bi => clique_infos[ci].var_names[bi])
              const den_vars = sentence_to_buckets(ci, e.given).map(bi => clique_infos[ci].var_names[bi])
              return { tag: 'divide', numerator: sum_vars(num_vars), denominator: sum_vars(den_vars) }
            }
            case 'negative': return { tag: 'negative', expr: trans_gen_proj(e.expr) }
            case 'plus': case 'minus': case 'multiply':
              return { tag: e.tag, left: trans_gen_proj(e.left), right: trans_gen_proj(e.right) }
            case 'divide': return { tag: 'divide', numerator: trans_gen_proj(e.numerator), denominator: trans_gen_proj(e.denominator) }
            case 'power': return { tag: 'power', base: trans_gen_proj(e.base), exponent: trans_gen_proj(e.exponent) }
            default: return e
          }
        }
        const gp_cs = guarded_orig.map(c => map_constraint(map_constraint(c, trans_gen_proj), e => simplify_real(e, positive_buckets)))
        const gp_cleared = gp_cs.map(c => map_constraint(clear_fractions(c, is_state_var, n_unknowns), e => simplify_real(e, positive_buckets)))
        if (gp_cleared.every(c => constraint_is_homogeneous(c, is_state_var))) {
          proj_cleared = gp_cleared
        }
      }

      if (proj_cleared !== undefined) {
        const lines: string[] = ['(set-logic QF_NRA)']
        for (const id of tt.variables.real) lines.push(`(declare-const ${real_variable_id(id)} Real)`)
        const info = clique_infos[0]
        for (const v of active_vars) {
          if (v !== pos_live) lines.push(`(declare-const ${v.slice(1)} Real)`)
        }
        for (const v of active_vars) {
          if (v !== pos_live) {
            lines.push(`(assert ${emit_c({ tag: regular || positive_buckets.has(v) ? 'greater_than' : 'greater_than_or_equal', left: { tag: 'variable', id: v }, right: lit_num(0) })})`)
          }
        }
        const sub_one = (e: RealExpr): RealExpr => {
          if (e.tag === 'variable' && e.id === pos_live) return lit_num(1)
          switch (e.tag) {
            case 'negative': return { tag: 'negative', expr: sub_one(e.expr) }
            case 'plus': case 'minus': case 'multiply': return { tag: e.tag, left: sub_one(e.left), right: sub_one(e.right) }
            case 'divide': return { tag: 'divide', numerator: sub_one(e.numerator), denominator: sub_one(e.denominator) }
            case 'power': return { tag: 'power', base: sub_one(e.base), exponent: sub_one(e.exponent) }
            default: return e
          }
        }
        for (const c of proj_cleared) lines.push(`(assert ${emit_c(map_constraint(c, e => simplify_real(sub_one(e), positive_buckets)))})`)
        lift_proj = {
          kind: 'reduced',
          cliques: [{
            state_to_bucket: info.orig_state_to_bucket,
            bucket_sizes: info.buckets.map(b => b.length),
            bucket_exprs: info.var_names.map(v =>
              zero_buckets.has(v) ? { kind: 'zero' }
                : v === pos_live ? { kind: 'one' }
                  : { kind: 'var', name: v.slice(1) }
            ),
          }],
          projective: true,
          separators: [],
        }
        smt_proj = lines.join('\n')
      }
    }
  }

  return {
    clique_count: tree.cliques.length,
    bucket_count: all_bucket_vars.length,
    active_count: active_vars.length,
    original_states: n_orig,
    zeroed_count: zero_buckets.size,
    instant_unsat,
    is_linear,
    work,
    smt_base,
    smt_cleared,
    smt_linear,
    lift_standard,
    smt_terms,
    lift_terms,
    smt_proj,
    lift_proj,
  }
}

// Generalized projective encoding for a single regular clique with conditional probabilities:
// Pr(E) -> sum(E) / sum(all), Pr(A|B) -> sum(A&B) / sum(B), fixing u_0 = 1.
const build_gen_proj = (tt: TruthTable, constraints: Constraint[], regular: boolean): { smtlib: string, lift: ModelLift } | undefined => {
  if (!regular) return undefined
  const n = tt.n_states()
  if (n <= 2 || n > 32) return undefined
  let has_given = false
  const scan_r = (e: RealExpr) => {
    if (e.tag === 'given_probability') has_given = true
    else if (e.tag === 'negative') scan_r(e.expr)
    else if (e.tag === 'power') scan_r(e.base)
    else if (e.tag === 'divide') { scan_r(e.numerator); scan_r(e.denominator) }
    else if (e.tag === 'plus' || e.tag === 'minus' || e.tag === 'multiply') { scan_r(e.left); scan_r(e.right) }
  }
  const scan_c = (c: Constraint) => {
    if (c.tag === 'negation') scan_c(c.constraint)
    else if (c.tag === 'conjunction' || c.tag === 'disjunction' || c.tag === 'conditional' || c.tag === 'biconditional') { scan_c(c.left); scan_c(c.right) }
    else { scan_r(c.left); scan_r(c.right) }
  }
  constraints.forEach(scan_c)
  if (!has_given) return undefined

  const all_indices = Array.from({ length: n }, (_, i) => i)
  const var_for = (i: number): RealExpr => i === 0 ? lit_num(1) : { tag: 'variable', id: `@u_${i}` }
  const sum_idx = (idxs: number[]): RealExpr => idxs.length === 0 ? lit_num(0) : idxs.map(var_for).reduce((a, b) => ({ tag: 'plus', left: a, right: b }))
  const S: RealExpr = sum_idx(all_indices)
  const trans_r = (e: RealExpr): RealExpr => {
    switch (e.tag) {
      case 'literal': case 'variable': return e
      case 'probability': {
        const d = tt.compute_dnf(e.arg)
        if (d.length === n) return lit_num(1)
        if (d.length === 0) return lit_num(0)
        return { tag: 'divide', numerator: sum_idx(d), denominator: S }
      }
      case 'given_probability': {
        const num = tt.compute_dnf({ tag: 'conjunction', left: e.arg, right: e.given })
        const den = tt.compute_dnf(e.given)
        return { tag: 'divide', numerator: sum_idx(num), denominator: sum_idx(den) }
      }
      case 'negative': return { tag: 'negative', expr: trans_r(e.expr) }
      case 'plus': case 'minus': case 'multiply': return { tag: e.tag, left: trans_r(e.left), right: trans_r(e.right) }
      case 'divide': return { tag: 'divide', numerator: trans_r(e.numerator), denominator: trans_r(e.denominator) }
      case 'power': return { tag: 'power', base: trans_r(e.base), exponent: trans_r(e.exponent) }
      default: return e
    }
  }
  const guarded = constraints.map(guard_div0_conditions_in_constraint).map(c => map_constraint(c, trans_r))
  const emit = (c: Constraint) => s_to_string(constraint_to_smtlib(c), false).split(real_variable_id('@')).join('')
  const lines = ['(set-logic QF_NRA)']
  for (const id of tt.variables.real) lines.push(`(declare-const ${real_variable_id(id)} Real)`)
  for (let i = 1; i < n; i++) lines.push(`(declare-const u_${i} Real)`)
  for (let i = 1; i < n; i++) lines.push(`(assert (> u_${i} 0))`)
  for (const c of guarded) lines.push(`(assert ${emit(c)})`)
  const lift: ModelLift = {
    kind: 'reduced',
    cliques: [{
      state_to_bucket: all_indices,
      bucket_sizes: all_indices.map(() => 1),
      bucket_exprs: all_indices.map(i => i === 0 ? { kind: 'one' } : { kind: 'var', name: `u_${i}` }),
    }],
    projective: true,
    separators: [],
  }
  return { smtlib: lines.join('\n'), lift }
}

const build_states_smt = (tt: TruthTable, constraints: Constraint[], regular: boolean): string => {
  const translated = translate(tt, constraints)
  const elim = tt.n_states() - 1
  const enriched = enrich_constraints(tt, elim, regular, translated)
  const [, eliminated] = eliminate_state_variable_index(tt.n_states(), elim, enriched)
  return constraints_to_smtlib_lines(tt, elim, eliminated).map(s => s_to_string(s, false)).join('\n')
}

// ---------------------------------------------------------------------------
// Sound unsat-only sum-sign relaxation (pigeonhole principle for sums of ratios)
//
// Whenever a top-level inequality sums k >= 2 rational/conditional terms against
// a constant bound (e.g., coherence averages (t_1 + ... + t_k)/k > 0), any model
// of the original constraint must make all summands well-defined and at least one
// summand satisfy t_i op (bound / k). Replacing the coupled sum with that
// disjunction decouples the denominators before Z3 clears them; if the relaxed
// problem is UNSAT, the original problem is guaranteed UNSAT.
// ---------------------------------------------------------------------------

type ExactRat = { num: bigint, den: bigint }

const bigint_gcd = (a: bigint, b: bigint): bigint => {
  let x = a < 0n ? -a : a
  let y = b < 0n ? -b : b
  while (y !== 0n) {
    const t = x % y
    x = y
    y = t
  }
  return x === 0n ? 1n : x
}

const norm_rat = (num: bigint, den: bigint): ExactRat => {
  if (den < 0n) {
    num = -num
    den = -den
  }
  if (num === 0n) return { num: 0n, den: 1n }
  const g = bigint_gcd(num, den)
  return { num: num / g, den: den / g }
}

const parse_exact_literal_rat = (value: number, source?: string): ExactRat | undefined => {
  // An ordinary decimal such as 0.5 carries no `source` (its double prints
  // back as typed), so its digits are read from the value, as elsewhere.
  const exact = literal_exact({ value, source })
  return exact && { num: exact.n, den: exact.d }
}

const eval_const_rat = (e: RealExpr): ExactRat | undefined => {
  switch (e.tag) {
    case 'literal': return parse_exact_literal_rat(e.value, e.source)
    case 'negative': {
      const r = eval_const_rat(e.expr)
      return r ? { num: -r.num, den: r.den } : undefined
    }
    case 'plus': {
      const a = eval_const_rat(e.left), b = eval_const_rat(e.right)
      return a && b ? norm_rat(a.num * b.den + b.num * a.den, a.den * b.den) : undefined
    }
    case 'minus': {
      const a = eval_const_rat(e.left), b = eval_const_rat(e.right)
      return a && b ? norm_rat(a.num * b.den - b.num * a.den, a.den * b.den) : undefined
    }
    case 'multiply': {
      const a = eval_const_rat(e.left), b = eval_const_rat(e.right)
      return a && b ? norm_rat(a.num * b.num, a.den * b.den) : undefined
    }
    case 'divide': {
      const a = eval_const_rat(e.numerator), b = eval_const_rat(e.denominator)
      if (!a || !b || b.num === 0n) return undefined
      return norm_rat(a.num * b.den, a.den * b.num)
    }
    default: return undefined
  }
}

const rat_to_real_expr = (r: ExactRat): RealExpr => {
  if (r.num === 0n) return { tag: 'literal', value: 0, source: '0' }
  const neg = r.num < 0n
  const abs = neg ? -r.num : r.num
  const num_expr: RealExpr = { tag: 'literal', value: Number(abs), source: abs.toString() }
  const base: RealExpr = r.den === 1n
    ? num_expr
    : { tag: 'divide', numerator: num_expr, denominator: { tag: 'literal', value: Number(r.den), source: r.den.toString() } }
  return neg ? { tag: 'negative', expr: base } : base
}

const negate_real_expr = (e: RealExpr): RealExpr =>
  e.tag === 'negative' ? e.expr : { tag: 'negative', expr: e }

const flatten_additive_terms = (e: RealExpr): RealExpr[] => {
  if (e.tag === 'plus') return [...flatten_additive_terms(e.left), ...flatten_additive_terms(e.right)]
  if (e.tag === 'minus') return [...flatten_additive_terms(e.left), ...flatten_additive_terms(e.right).map(negate_real_expr)]
  if (e.tag === 'negative') return flatten_additive_terms(e.expr).map(negate_real_expr)
  return [e]
}

const expr_has_ratio_or_given = (e: RealExpr): boolean => {
  switch (e.tag) {
    case 'divide':
    case 'given_probability':
      return true
    case 'negative':
      return expr_has_ratio_or_given(e.expr)
    case 'plus':
    case 'minus':
    case 'multiply':
      return expr_has_ratio_or_given(e.left) || expr_has_ratio_or_given(e.right)
    case 'power':
      return expr_has_ratio_or_given(e.base) || expr_has_ratio_or_given(e.exponent)
    default:
      return false
  }
}

type OrderOp = 'greater_than' | 'greater_than_or_equal' | 'less_than' | 'less_than_or_equal' | 'equal'

const flip_order_op = (op: OrderOp): OrderOp => {
  switch (op) {
    case 'greater_than': return 'less_than'
    case 'greater_than_or_equal': return 'less_than_or_equal'
    case 'less_than': return 'greater_than'
    case 'less_than_or_equal': return 'greater_than_or_equal'
    case 'equal': return 'equal'
  }
}

const extract_sum_relaxation_branches = (c: Constraint, eq_dir?: 'ge' | 'le'): Constraint[] | undefined => {
  if (
    c.tag !== 'greater_than' && c.tag !== 'greater_than_or_equal' &&
    c.tag !== 'less_than' && c.tag !== 'less_than_or_equal' &&
    !(c.tag === 'equal' && eq_dir !== undefined)
  ) {
    return undefined
  }
  const r_const = eval_const_rat(c.right)
  const l_const = eval_const_rat(c.left)
  if ((r_const === undefined) === (l_const === undefined)) {
    return undefined
  }
  let expr: RealExpr = r_const !== undefined ? c.left : c.right
  let bound: ExactRat = r_const !== undefined ? r_const : l_const!
  let op: OrderOp = r_const !== undefined ? c.tag : flip_order_op(c.tag)

  // Unwrap top-level nonzero constant factors/divisors (e.g., (t1 + t2 + t3) / 3 > 0).
  for (let depth = 0; depth < 8; depth++) {
    if (expr.tag === 'negative') {
      bound = { num: -bound.num, den: bound.den }
      op = flip_order_op(op)
      expr = expr.expr
      continue
    }
    if (expr.tag === 'divide') {
      const d = eval_const_rat(expr.denominator)
      if (d !== undefined && d.num !== 0n) {
        bound = norm_rat(bound.num * d.num, bound.den * d.den)
        if (d.num < 0n) op = flip_order_op(op)
        expr = expr.numerator
        continue
      }
    }
    if (expr.tag === 'multiply') {
      const lc = eval_const_rat(expr.left)
      if (lc !== undefined && lc.num !== 0n) {
        bound = norm_rat(bound.num * lc.den, bound.den * lc.num)
        if (lc.num < 0n) op = flip_order_op(op)
        expr = expr.right
        continue
      }
      const rc = eval_const_rat(expr.right)
      if (rc !== undefined && rc.num !== 0n) {
        bound = norm_rat(bound.num * rc.den, bound.den * rc.num)
        if (rc.num < 0n) op = flip_order_op(op)
        expr = expr.left
        continue
      }
    }
    break
  }

  const terms = flatten_additive_terms(expr)
  const non_const: RealExpr[] = []
  for (const t of terms) {
    const tc = eval_const_rat(t)
    if (tc !== undefined) {
      bound = norm_rat(bound.num * tc.den - tc.num * bound.den, bound.den * tc.den)
    } else {
      non_const.push(t)
    }
  }
  if (non_const.length < 2 || non_const.length > 16) {
    return undefined
  }
  let ratio_count = 0
  for (const t of non_const) {
    if (expr_has_ratio_or_given(t)) ratio_count++
  }
  if (ratio_count < 2) {
    return undefined
  }

  const thresh = rat_to_real_expr(norm_rat(bound.num, bound.den * BigInt(non_const.length)))
  const cmp: Exclude<OrderOp, 'equal'> = op === 'equal'
    ? (eq_dir === 'le' ? 'less_than_or_equal' : 'greater_than_or_equal')
    : op
  return non_const.map((t): Constraint => ({ tag: cmp, left: t, right: thresh }))
}

const flatten_top_conjuncts = (c: Constraint): Constraint[] =>
  c.tag === 'conjunction' ? [...flatten_top_conjuncts(c.left), ...flatten_top_conjuncts(c.right)] : [c]

/**
 * Finds the first top-level sum-of-ratios constraint and returns sound unsat-only
 * case-split branch sets: each returned item is a list of branch constraint arrays
 * whose joint unsatisfiability implies the original problem is UNSAT.
 */
const build_sum_sign_branch_sets = (constraints: Constraint[]): Constraint[][][] => {
  const flat = constraints.flatMap(flatten_top_conjuncts)
  for (let i = 0; i < flat.length; i++) {
    const branches = extract_sum_relaxation_branches(flat[i], undefined)
    if (branches !== undefined) {
      return [branches.map(b => [...flat.slice(0, i), b, ...flat.slice(i + 1)])]
    }
  }
  for (let i = 0; i < flat.length; i++) {
    const ge_branches = extract_sum_relaxation_branches(flat[i], 'ge')
    if (ge_branches !== undefined) {
      const le_branches = extract_sum_relaxation_branches(flat[i], 'le')!
      return [
        ge_branches.map(b => [...flat.slice(0, i), b, ...flat.slice(i + 1)]),
        le_branches.map(b => [...flat.slice(0, i), b, ...flat.slice(i + 1)]),
      ]
    }
  }
  return []
}

// Z3 reads an input on the page's own thread, before the attempt's clock
// starts: about a third of a second per million characters. A short attempt
// whose input would take as long to read as the attempt may run is left out.
const INPUT_CHARS_PER_MS = 1000
// The solver text reaches Z3 through its 20 MB stack; a longer text stops Z3
// for every later solve until the page is reloaded.
const MAX_INPUT_CHARS = 16_000_000
// With `remaining_share`, `ms` is only an upper limit; this one never binds.
const NO_LIMIT_MS = 86_400_000

/**
 * Builds the complete exact solver plan for a problem: structural reductions,
 * pure linear fast path, projective encodings, term-coordinate portfolio, and
 * sound one-sided monotonicity shortcuts. The fallback is always the usual
 * input (`states_smtlib`). When the reduction changes the unknowns, the reduced
 * input is the last attempt, with half of the time then left; the usual input
 * has the other half, so a problem that it answers is not lost to a reduced
 * input that is harder for Z3.
 */
export const build_solver_plan = (tt: TruthTable, constraints: Constraint[], regular: boolean, states_smtlib: string): SolverPlan => {
  const usual = { fallback_smtlib: states_smtlib, fallback_lift: { kind: 'direct' } as ModelLift }
  if (tt.n_letters() === 0) {
    return { instant_unsat: false, attempts: [], ...usual }
  }

  let red: ReducedEncoding | undefined
  try {
    red = build_reduced(tt, constraints, regular)
  } catch (error) {
    console.error('Unable to build reduced solver input', error)
    red = undefined
  }

  if (red?.instant_unsat) {
    return { instant_unsat: true, attempts: [], ...usual }
  }

  // 1. Pure linear fast path (QF_LRA): exact and complete with full budget.
  if (red?.is_linear && red.smt_linear !== undefined) {
    const linear = red.smt_linear()
    if (linear.length <= MAX_INPUT_CHARS) {
      return {
        instant_unsat: false,
        attempts: [{
          smtlib: linear,
          strategy: { tactic: 'qflra' },
          ms: 1000,
          accept: 'both',
          lift: red.lift_standard,
          full_budget: true,
        }],
        ...usual,
      }
    }
    // Too long for Z3 to take: plan as if there were no reduction.
    red = undefined
  }

  const attempts: PlannedAttempt[] = []
  // A short attempt is added only if Z3 can read its input in a fraction of its time.
  const add = (attempt: PlannedAttempt, read_budget_ms = attempt.ms) => {
    const chars = (attempt.unsat_branches ?? [attempt.smtlib]).reduce((total, text) => total + text.length, 0)
    if (chars <= read_budget_ms * INPUT_CHARS_PER_MS) attempts.push(attempt)
  }
  const structural_shrink = red !== undefined && (red.clique_count > 1 || red.bucket_count < red.original_states)
  const shrank = red !== undefined && red.active_count < red.original_states

  // Sound unsat-only sum-sign case split: decouples sums of >= 2 ratio/conditional
  // terms against a constant (e.g., coherence averages) into independent per-summand
  // branches so Z3 never mixes their denominators or polynomials together.
  // Each branch is reduced on its own, so on a large table the split is not made.
  const sum_sign_branch_groups: string[][] = []
  const branch_sets = red === undefined ? [] : build_sum_sign_branch_sets(constraints)
  const branch_count = branch_sets.reduce((total, set) => total + set.length, 0)
  for (const branch_constraints of red !== undefined && red.work * branch_count <= MAX_REDUCTION_WORK ? branch_sets : []) {
    const branch_smts: string[] = []
    let all_instant_unsat = true
    for (const bc of branch_constraints) {
      let red_b: ReducedEncoding | undefined
      try {
        red_b = build_reduced(tt, bc, regular)
      } catch {
        red_b = undefined
      }
      if (red_b?.instant_unsat) continue
      all_instant_unsat = false
      branch_smts.push(red_b?.smt_proj ?? red_b?.smt_cleared() ?? build_states_smt(tt, bc, regular))
    }
    if (all_instant_unsat) {
      return { instant_unsat: true, attempts: [], ...usual }
    }
    sum_sign_branch_groups.push(branch_smts)
    add({
      smtlib: branch_smts[0],
      unsat_branches: branch_smts,
      strategy: { tactic: 'pre-nlsat', params: { variable_ordering_strategy: 1 } },
      ms: 300,
      accept: 'unsat-only',
    })
  }

  // Term-coordinate inputs: on the reduced problem when the reduction changes
  // the unknowns, on the whole table otherwise.
  const terms_input = (strict: boolean, kind: SolverInputKind, reduced = structural_shrink): { smtlib: string, lift?: ModelLift } | undefined => {
    try {
      if (red !== undefined && reduced) {
        const smtlib = red.smt_terms(kind, strict)
        return smtlib === undefined ? undefined : { smtlib, lift: red.lift_terms }
      }
      const smtlib = solver_input(tt, constraints, strict, kind)
      return smtlib === undefined ? undefined : { smtlib }
    } catch (error) {
      console.error(`Unable to build the ${kind} solver input`, error)
      return undefined
    }
  }

  // 2. Structural shrinkage (clique decomposition or coarsest partition): reduced encodings first.
  if (red !== undefined && structural_shrink) {
    if (red.smt_proj !== undefined && red.lift_proj !== undefined) {
      add({ smtlib: red.smt_proj, strategy: { tactic: 'pre-nlsat', params: { variable_ordering_strategy: 1 } }, ms: 120, lift: red.lift_proj })
    }
    add({ smtlib: red.smt_cleared(), strategy: { tactic: 'default' }, ms: 200, lift: red.lift_standard })
    add({ smtlib: red.smt_base(), strategy: { tactic: 'default' }, ms: 150, lift: red.lift_standard })
    add({ smtlib: red.smt_cleared(), strategy: { tactic: 'pre-nlsat', params: { lws: false } }, ms: 250, lift: red.lift_standard })
    add({ smtlib: red.smt_cleared(), strategy: { tactic: 'pre-nlsat', params: { variable_ordering_strategy: 1 } }, ms: 250, lift: red.lift_standard })
  } else if (red?.smt_proj !== undefined && red.lift_proj !== undefined) {
    // A homogeneous problem can hinge on this one attempt (Simpson bounds).
    // Give it extra weight within the short-attempt budget, keeping the
    // original size cap so we never send a larger input on that account.
    add({ smtlib: red.smt_proj, strategy: { tactic: 'pre-nlsat', params: { variable_ordering_strategy: 1 } }, ms: 400, lift: red.lift_proj }, 100)
  }

  // 3. Fast term-coordinate slices.
  const terms = terms_input(regular, 'terms')
  const terms_cleared = terms_input(regular, 'terms_cleared')
  if (terms !== undefined) {
    add({ ...terms, strategy: { tactic: 'default' }, ms: 200 })
    add({ ...terms, strategy: { tactic: 'qfnra-nlsat', params: { reorder: false } }, ms: 200 })
    add({ ...terms, strategy: { tactic: 'pre-nlsat', params: { variable_ordering_strategy: 2 } }, ms: 250 })
  }

  // On small tables the original term basis can solve a chain of
  // conditionals much faster than the reduced basis. Keep one short try.
  if (structural_shrink && tt.n_states() <= MAX_STATES_FOR_TERMS) {
    const full = terms_input(regular, 'terms', false)
    if (full) add({ ...full, strategy: { tactic: 'qfnra-nlsat', params: { reorder: false } }, ms: 200 })
  }

  // Zero-only shrinkage (e.g. Wason theorems where Pr(B | H & R) = 1 zeroes one state).
  if (red !== undefined && !structural_shrink && shrank) {
    add({ smtlib: red.smt_base(), strategy: { tactic: 'default' }, ms: 150, lift: red.lift_standard })
    add({ smtlib: red.smt_cleared(), strategy: { tactic: 'pre-nlsat', params: { variable_ordering_strategy: 1 } }, ms: 300, lift: red.lift_standard })
  }

  // 4. Generalized projective scaling for conditional-heavy Regular problems.
  if (!shrank && red?.smt_proj === undefined) {
    const gen_proj = build_gen_proj(tt, constraints, regular)
    if (gen_proj !== undefined) {
      add({ smtlib: gen_proj.smtlib, strategy: { tactic: 'default' }, ms: 150, lift: gen_proj.lift })
    }
  }

  // Deeper sum-sign case split (e.g., non-regular coherence theorems), bounded by
  // a share of remaining time so earlier attempts are never starved.
  for (const branch_smts of sum_sign_branch_groups) {
    add({
      smtlib: branch_smts[0],
      unsat_branches: branch_smts,
      strategy: { tactic: 'pre-nlsat', params: { variable_ordering_strategy: 1 } },
      ms: 9000,
      remaining_share: 0.25,
      accept: 'unsat-only',
    })
  }

  // 5. Raw states/vos1 + sound one-sided monotonicity shortcuts.
  //    - When regular=true: a non-regular attempt is accepted ONLY on UNSAT.
  //    - When regular=false: a regular attempt is accepted ONLY on SAT.
  add({ smtlib: states_smtlib, strategy: { tactic: 'qfnra-nlsat', params: { variable_ordering_strategy: 1 } }, ms: 200 })
  if (regular) {
    if (states_smtlib.length <= 200 * INPUT_CHARS_PER_MS) {
      const non_reg_states = build_states_smt(tt, constraints, false)
      add({ smtlib: non_reg_states, strategy: { tactic: 'qfnra-nlsat', params: { variable_ordering_strategy: 1 } }, ms: 200, accept: 'unsat-only' })
    }
  } else {
    const reg_terms = terms_input(true, 'terms')
    if (reg_terms !== undefined) {
      // The strict reduced problem can be much easier than the original
      // (e.g. five-way independence plus unrelated events). Preserve its
      // chance to finish on slower machines and keep the same input cap.
      const ms = structural_shrink ? 700 : 250
      add({ ...reg_terms, strategy: { tactic: 'pre-nlsat', params: { variable_ordering_strategy: 2 } }, ms, accept: 'sat-only' }, 250)
    }
  }

  // 6. Complementary raw vos2, smt, and terms_cleared slices.
  if (terms !== undefined) {
    add({ ...terms, strategy: { tactic: 'qfnra-nlsat', params: { variable_ordering_strategy: 2 } }, ms: 800 })
    add({ ...terms, strategy: { tactic: 'smt' }, ms: 250 })
  }
  if (terms_cleared !== undefined) {
    add({ ...terms_cleared, strategy: { tactic: 'default' }, ms: 500 })
  }

  // 7. Longer slices for genuinely hard problems.
  if (red !== undefined && structural_shrink) {
    add({ smtlib: red.smt_cleared(), strategy: { tactic: 'default' }, ms: 2000, lift: red.lift_standard })
    // The usual input as the fallback will run it, so that a problem it
    // answers in seconds does not wait for the reduced input's long turn.
    add({ smtlib: states_smtlib, strategy: { tactic: 'default' }, ms: 3000 })
  }
  add({ smtlib: states_smtlib, strategy: { tactic: 'qfnra-nlsat', params: { variable_ordering_strategy: 1 } }, ms: 2000 })
  if (terms_cleared !== undefined) {
    add({ ...terms_cleared, strategy: { tactic: 'default' }, ms: 2000 })
  }

  // 8. The reduced input once more, with half of the time that is left. The
  //    usual input then has the rest.
  if (red !== undefined && structural_shrink && red.smt_cleared().length <= MAX_INPUT_CHARS) {
    attempts.push({ smtlib: red.smt_cleared(), strategy: { tactic: 'default' }, ms: NO_LIMIT_MS, remaining_share: 0.5, lift: red.lift_standard })
  }

  return { instant_unsat: false, attempts, ...usual }
}

// Exact structural reductions, alternative solver inputs, and portfolio plans
// for PrSAT 3.1 (Classical, ERS, and CCK semantics).
//
// Before falling back to the full state-variable encoding, a solve builds
// exact reformulations (and 100%-sound one-sided monotonicity shortcuts):
//   1. Junction-tree (chordal clique) decomposition across letter co-occurrence
//      clusters (base 2 for Classical/ERS; base 3 for CCK).
//   2. Coarsest distinguishing partition (quotient sigma-algebra) per clique,
//      merging states indistinguishable on every event and separator letter.
//   3. Top-level zero-state propagation and sound constant folding (with
//      instant UNSAT detection when a forced-zero bucket is known positive).
//   4. Trivalent ite-elimination whenever a probability denominator is proven
//      strictly positive (automatic under Regularity).
//   5. Pure linear fast path (QF_LRA) when cleared constraints have degree <= 1.
//   6. Projective scaling (homogeneous and generalized projective) when a
//      strictly positive state is known, eliminating the sum=1 hyperplane.
//   7. Term-coordinate reformulations (classical) and preprocessed Z3 5.5.0
//      nlsat tactic pipelines.
// Every SAT model from a reduced or projective input is lifted exactly back to
// all original truth-table states (preserving Regularity a_i > 0 and exact
// algebraic irrationals).
import {
  constraint_to_smtlib,
  constraints_to_smtlib_lines,
  eliminate_state_variable_index,
  enrich_constraints,
  guard_div0_conditions_in_constraint,
  letter_string,
  real_variable_id,
  sentence_builder,
  state_index_id,
  translate,
  TruthTable,
} from './pr_sat'
import { evaluate_cooper_sentence, translate_constraints_cooper } from './cooper'
import { evaluate_cck_sentence, table_truth_value, translate_constraints_cck, type CCKTruthValue } from './cck'
import { s_to_string } from './s'
import type { PrSat, SentenceMap } from './types'

type Sentence = PrSat['Sentence']
type RealExpr = PrSat['RealExpr']
type Constraint = PrSat['Constraint']
type Letter = SentenceMap['letter']
type StateSum = Extract<RealExpr, { tag: 'state_variable_sum' }>

export type SolverInputKind = 'terms' | 'terms_cleared'
export type TrivalentMode = 'ers' | 'cck'

export type SolverStrategy =
  | { tactic: 'qflra' }
  | { tactic: 'default' }
  | { tactic: 'qfnra-nlsat', params?: Record<string, number | boolean> }
  | { tactic: 'pre-nlsat', params?: Record<string, number | boolean> }
  | { tactic: 'smt' }

export type AttemptAccept = 'both' | 'sat-only' | 'unsat-only'

/**
 * Exact recipe for lifting a SAT model on reduced or projective variables back
 * to the full original truth-table states a_0 .. a_{n-1}.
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
      // Original state index i -> separator assignment id (0 .. B^|S|-1).
      state_to_sep_id: number[]
      // Separator assignment id -> bucket indices in clique_a matching it.
      sep_buckets: number[][]
    }>
  }

export type PlannedAttempt = {
  smtlib: string
  // Optional list of independent branch SMT-LIB inputs for an `unsat-only` case
  // split: the attempt returns `unsat` iff every branch returns `unsat`.
  unsat_branches?: string[]
  strategy: SolverStrategy
  ms: number
  accept?: AttemptAccept
  lift?: ModelLift
  // When true (e.g. exact QF_LRA fast path), give the attempt the full solve budget.
  full_budget?: boolean
  // Optional cap as a fraction of remaining time (excluded from `planned` scaling).
  remaining_share?: number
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
const is_lit = (e: RealExpr, v: number): boolean => e.tag === 'literal' && e.value === v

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
    case 'ite': return {
      ...e,
      condition: map_constraint(e.condition, sub => map_real(sub, f)),
      then_expr: map_real(e.then_expr, f),
      else_expr: map_real(e.else_expr, f),
    }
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
    case 'ite': return nonnegative_expr(e.then_expr, is_nonneg_var) && nonnegative_expr(e.else_expr, is_nonneg_var)
    default: return false
  }
}

/** True when the expression is guaranteed strictly positive in every model of the current reduction. */
const strictly_positive_expr = (e: RealExpr, positive_vars: ReadonlySet<string>): boolean => {
  switch (e.tag) {
    case 'literal': return e.value > 0
    case 'variable': return positive_vars.has(e.id)
    case 'plus': {
      const lp = strictly_positive_expr(e.left, positive_vars)
      const rp = strictly_positive_expr(e.right, positive_vars)
      const ln = nonnegative_expr(e.left, id => id.startsWith('@b_'))
      const rn = nonnegative_expr(e.right, id => id.startsWith('@b_'))
      return (lp && rn) || (rp && ln)
    }
    case 'multiply': return strictly_positive_expr(e.left, positive_vars) && strictly_positive_expr(e.right, positive_vars)
    case 'divide': return strictly_positive_expr(e.numerator, positive_vars) && strictly_positive_expr(e.denominator, positive_vars)
    case 'power': return strictly_positive_expr(e.base, positive_vars)
    case 'ite': return strictly_positive_expr(e.then_expr, positive_vars) && strictly_positive_expr(e.else_expr, positive_vars)
    default: return false
  }
}

// ---------- clearing fractions ----------
type Fraction = { n: RealExpr, d: RealExpr[] }
const expr_key = (e: RealExpr): string => JSON.stringify(e)
const without = (all: RealExpr[], remove: RealExpr[]): RealExpr[] => {
  const rest = [...all]
  for (const r of remove) {
    const i = rest.findIndex(x => expr_key(x) === expr_key(r))
    if (i >= 0) rest.splice(i, 1)
  }
  return rest
}
const common = (a: RealExpr[], b: RealExpr[]): RealExpr[] => {
  const rest = [...b], shared: RealExpr[] = []
  for (const x of a) {
    const i = rest.findIndex(y => expr_key(y) === expr_key(x))
    if (i >= 0) { shared.push(x); rest.splice(i, 1) }
  }
  return shared
}
const MAX_CLEARED_POWER = 8
const to_fraction = (e: RealExpr): Fraction | undefined => {
  switch (e.tag) {
    case 'literal': case 'variable': case 'state_variable_sum': return { n: e, d: [] }
    case 'negative': {
      const a = to_fraction(e.expr)
      return a && { n: { tag: 'negative', expr: a.n }, d: a.d }
    }
    case 'plus': case 'minus': {
      const a = to_fraction(e.left), b = to_fraction(e.right)
      if (!a || !b) return undefined
      const shared = common(a.d, b.d), da = without(a.d, shared), db = without(b.d, shared)
      return { n: { tag: e.tag, left: times(a.n, db), right: times(b.n, da) }, d: [...shared, ...da, ...db] }
    }
    case 'multiply': {
      const a = to_fraction(e.left), b = to_fraction(e.right)
      return a && b ? { n: { tag: 'multiply', left: a.n, right: b.n }, d: [...a.d, ...b.d] } : undefined
    }
    case 'divide': {
      const a = to_fraction(e.numerator), b = to_fraction(e.denominator)
      if (!a || !b) return undefined
      // Cancel denominator factors shared by numerator and denominator (already
      // guarded nonzero), halving degree on expressions like (x - y) / (x + y).
      const shared = common(a.d, b.d), da = without(a.d, shared), db = without(b.d, shared)
      return { n: times(a.n, db), d: [...da, b.n] }
    }
    case 'power': {
      const a = to_fraction(e.base)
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

const clear_fractions = (c: Constraint, is_nonneg_var: (id: string) => boolean = () => false): Constraint => map_constraint(c, e => e, node => {
  if (node.tag === 'negation' || node.tag === 'conjunction' || node.tag === 'disjunction' || node.tag === 'conditional' || node.tag === 'biconditional') return node
  const l = to_fraction(node.left), r = to_fraction(node.right)
  if (!l || !r || (l.d.length === 0 && r.d.length === 0)) return node
  const shared = common(l.d, r.d), dl = without(l.d, shared), dr = without(r.d, shared)
  const signed = (xs: RealExpr[]): RealExpr[] => xs.filter(x => !nonnegative_expr(x, is_nonneg_var))
  const unsigned = (xs: RealExpr[]): RealExpr[] => xs.filter(x => nonnegative_expr(x, is_nonneg_var))
  // Multiply both sides by each positive factor once and by every other factor squared.
  const left = times(l.n, [...unsigned(dr), ...signed(dr), ...signed(dr), ...signed(dl), ...signed(shared)])
  const right = times(r.n, [...unsigned(dl), ...signed(dl), ...signed(dl), ...signed(dr), ...signed(shared)])
  return { ...node, left, right }
})

// ---------- term coordinates ----------
const MAX_STATES_FOR_TERMS = 64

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
 * The classical SMT-LIB input of the given kind (`terms` or `terms_cleared`), or
 * undefined when it does not apply (no compound probability term, or > 64 states).
 */
export const solver_input = (tt: TruthTable, constraints: Constraint[], regular: boolean, kind: SolverInputKind): string | undefined => {
  const n = tt.n_states()
  let guarded = translate(tt, constraints).map(c => guard_div0_conditions_in_constraint(c))
  if (kind === 'terms_cleared') guarded = guarded.map(c => clear_fractions(c))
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
      case 'ite': visit_c(e.condition); visit_real(e.then_expr); visit_real(e.else_expr); break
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
    case 'literal': return e.value === 0 ? 'zero' : 0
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
      const k = e.exponent.tag === 'literal' ? e.exponent.value
        : e.exponent.tag === 'negative' && e.exponent.expr.tag === 'literal' ? -e.exponent.expr.value : NaN
      if (b === undefined || !Number.isInteger(k)) return undefined
      if (k === 0) return 0
      if (b === 'zero') return k > 0 ? 'zero' : undefined
      return b * k
    }
    case 'ite': {
      if (!constraint_is_homogeneous(e.condition, is_state_var)) return undefined
      const l = homog_degree(e.then_expr, is_state_var), r = homog_degree(e.else_expr, is_state_var)
      if (l === undefined || r === undefined) return undefined
      if (l === 'zero') return r
      if (r === 'zero') return l
      return l === r ? l : undefined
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
    case 'divide': return is_lra_const(e.numerator) && e.denominator.tag === 'literal' && e.denominator.value !== 0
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
      const k = e.exponent.tag === 'literal' ? e.exponent.value : NaN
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
      if (expr_key(l) === expr_key(r)) return lit_num(0)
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
        if (expr_key(n) === expr_key(d)) return lit_num(1)
        if (n.tag === 'negative' && expr_key(n.expr) === expr_key(d)) return { tag: 'negative', expr: lit_num(1) }
      }
      return { tag: 'divide', numerator: n, denominator: d }
    }
    case 'power': {
      const b = simplify_real(e.base, positive_vars)
      if (e.exponent.tag === 'literal') {
        if (e.exponent.value === 0) return lit_num(1)
        if (e.exponent.value === 1) return b
        if (is_lit(b, 0) && e.exponent.value > 0) return lit_num(0)
        if (is_lit(b, 1)) return lit_num(1)
      }
      return { ...e, base: b }
    }
    case 'ite': {
      const cond = map_constraint(e.condition, sub => simplify_real(sub, positive_vars))
      const th = simplify_real(e.then_expr, positive_vars)
      const el = simplify_real(e.else_expr, positive_vars)
      if (cond.tag === 'equal') {
        if (is_lit(cond.right, 0) && strictly_positive_expr(cond.left, positive_vars)) return el
        if (is_lit(cond.left, 0) && strictly_positive_expr(cond.right, positive_vars)) return el
        if (is_lit(cond.left, 0) && is_lit(cond.right, 0)) return th
      }
      return { tag: 'ite', condition: cond, then_expr: th, else_expr: el }
    }
    default: return e
  }
}

const subst_vars = (e: RealExpr, replace: (id: string) => RealExpr | undefined): RealExpr => {
  if (e.tag === 'variable') {
    const r = replace(e.id)
    if (r !== undefined) return r
  }
  switch (e.tag) {
    case 'negative': return { tag: 'negative', expr: subst_vars(e.expr, replace) }
    case 'plus': case 'minus': case 'multiply':
      return { tag: e.tag, left: subst_vars(e.left, replace), right: subst_vars(e.right, replace) }
    case 'divide': return { tag: 'divide', numerator: subst_vars(e.numerator, replace), denominator: subst_vars(e.denominator, replace) }
    case 'power': return { tag: 'power', base: subst_vars(e.base, replace), exponent: subst_vars(e.exponent, replace) }
    case 'ite': return {
      tag: 'ite',
      condition: map_constraint(e.condition, sub => subst_vars(sub, replace)),
      then_expr: subst_vars(e.then_expr, replace),
      else_expr: subst_vars(e.else_expr, replace),
    }
    default: return e
  }
}

const extract_top_level = (c: Constraint): Constraint[] =>
  c.tag === 'conjunction' ? [...extract_top_level(c.left), ...extract_top_level(c.right)] : [c]

type ReducedEncoding = {
  clique_count: number
  bucket_count: number
  active_count: number
  original_states: number
  zeroed_count: number
  instant_unsat: boolean
  is_linear: boolean
  smt_base: string
  smt_cleared: string
  smt_linear?: string
  lift_standard: ModelLift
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
  const collect_ev_real = (e: RealExpr) => {
    switch (e.tag) {
      case 'probability': add_event(find_clique(e.arg), e.arg); break
      case 'given_probability': {
        const ci = find_clique({ tag: 'conjunction', left: e.arg, right: e.given })
        add_event(ci, { tag: 'conjunction', left: e.arg, right: e.given })
        add_event(ci, e.given)
        break
      }
      case 'negative': collect_ev_real(e.expr); break
      case 'power': collect_ev_real(e.base); collect_ev_real(e.exponent); break
      case 'divide': collect_ev_real(e.numerator); collect_ev_real(e.denominator); break
      case 'plus': case 'minus': case 'multiply': collect_ev_real(e.left); collect_ev_real(e.right); break
      case 'ite': collect_ev_c(e.condition); collect_ev_real(e.then_expr); collect_ev_real(e.else_expr); break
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
  }
  const n_orig = tt.n_states()
  const clique_infos: CliqueInfo[] = tree.cliques.map((letters, ci) => {
    const k = letters.length
    const n_states = 1 << k
    const evs = clique_events[ci]
    const sig_map = new Map<string, number>()
    const buckets: number[][] = []
    const local_state_to_bucket: number[] = new Array<number>(n_states)
    for (let s = 0; s < n_states; s++) {
      const get_val = (l: Letter): boolean => {
        const idx = letters.findIndex(x => letter_string(x) === letter_string(l))
        return ((s >> (k - 1 - idx)) & 1) === 0
      }
      const sig = evs.map(ev => eval_sentence(get_val, ev) ? '1' : '0').join('')
      let bi = sig_map.get(sig)
      if (bi === undefined) {
        bi = buckets.length
        sig_map.set(sig, bi)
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
    return { letters, n_states, buckets, local_state_to_bucket, orig_state_to_bucket, var_names }
  })

  const sentence_to_buckets = (ci: number, s: Sentence): number[] => {
    const info = clique_infos[ci]
    const k = info.letters.length
    const hit = new Set<number>()
    for (let st = 0; st < info.n_states; st++) {
      const get_val = (l: Letter): boolean => {
        const idx = info.letters.findIndex(x => letter_string(x) === letter_string(l))
        return ((st >> (k - 1 - idx)) & 1) === 0
      }
      if (eval_sentence(get_val, s)) hit.add(info.local_state_to_bucket[st])
    }
    return [...hit].sort((a, b) => a - b)
  }

  // Zero-state propagation from top-level asserted conjunctions only.
  const zero_buckets = new Set<string>()
  const positive_buckets = new Set<string>()
  const all_bucket_vars: string[] = []
  clique_infos.forEach(info => info.var_names.forEach(v => all_bucket_vars.push(v)))
  if (regular) all_bucket_vars.forEach(v => positive_buckets.add(v))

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
      if (c.right.tag === 'literal' && (c.right.value === 0 || c.right.value === 1)) mark_zero_one(c.left, c.right.value)
      if (c.left.tag === 'literal' && (c.left.value === 0 || c.left.value === 1)) mark_zero_one(c.right, c.left.value)
    } else if (c.tag === 'less_than_or_equal') {
      if (c.right.tag === 'literal' && c.right.value === 0) mark_zero_one(c.left, 0)
      if (c.left.tag === 'literal' && c.left.value === 1) mark_zero_one(c.right, 1)
    } else if (c.tag === 'greater_than_or_equal') {
      if (c.right.tag === 'literal' && c.right.value === 1) mark_zero_one(c.left, 1)
      if (c.left.tag === 'literal' && c.left.value === 0) mark_zero_one(c.right, 0)
    } else if (c.tag === 'greater_than') {
      if (c.right.tag === 'literal' && c.right.value === 0 && c.left.tag === 'probability') {
        const ci = find_clique(c.left.arg)
        const bs = sentence_to_buckets(ci, c.left.arg)
        if (bs.length === 1) positive_buckets.add(clique_infos[ci].var_names[bs[0]])
      }
    } else if (c.tag === 'less_than') {
      if (c.left.tag === 'literal' && c.left.value === 0 && c.right.tag === 'probability') {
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

  const sum_vars = (vars: string[]): RealExpr => {
    const live = vars.filter(v => !zero_buckets.has(v))
    if (live.length === 0) return lit_num(0)
    return live.map<RealExpr>(v => ({ tag: 'variable', id: v })).reduce((a, b) => ({ tag: 'plus', left: a, right: b }))
  }

  const trans_real = (e: RealExpr, collapse_full_clique: boolean): RealExpr => {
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
        return sum_vars(vars)
      }
      case 'given_probability': {
        const ci = find_clique({ tag: 'conjunction', left: e.arg, right: e.given })
        const num_vars = sentence_to_buckets(ci, { tag: 'conjunction', left: e.arg, right: e.given }).map(bi => clique_infos[ci].var_names[bi])
        const den_vars = sentence_to_buckets(ci, e.given).map(bi => clique_infos[ci].var_names[bi])
        if (collapse_full_clique) {
          const live_in_clique = clique_infos[ci].var_names.filter(v => !zero_buckets.has(v))
          const hit = new Set(den_vars)
          if (live_in_clique.length > 0 && live_in_clique.every(v => hit.has(v))) return sum_vars(num_vars)
        }
        return { tag: 'divide', numerator: sum_vars(num_vars), denominator: sum_vars(den_vars) }
      }
      case 'negative': return { tag: 'negative', expr: trans_real(e.expr, collapse_full_clique) }
      case 'plus': case 'minus': case 'multiply':
        return { tag: e.tag, left: trans_real(e.left, collapse_full_clique), right: trans_real(e.right, collapse_full_clique) }
      case 'divide': return { tag: 'divide', numerator: trans_real(e.numerator, collapse_full_clique), denominator: trans_real(e.denominator, collapse_full_clique) }
      case 'power': return { tag: 'power', base: trans_real(e.base, collapse_full_clique), exponent: trans_real(e.exponent, collapse_full_clique) }
      case 'ite': return {
        tag: 'ite',
        condition: map_constraint(e.condition, sub => trans_real(sub, collapse_full_clique)),
        then_expr: trans_real(e.then_expr, collapse_full_clique),
        else_expr: trans_real(e.else_expr, collapse_full_clique),
      }
      default: return e
    }
  }

  const guarded_orig = constraints.map(c => guard_div0_conditions_in_constraint(c))

  // Exact unused-bucket zeroing for non-regular strictly homogeneous single-clique
  // problems (e.g., all constraints conditioned on K so ~K is unused).
  if (!regular && !instant_unsat && clique_infos.length === 1) {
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
      const pre_cleared = pre_h.map(c => map_constraint(clear_fractions(c, is_state_var), e => simplify_real(e, positive_buckets)))
      if (pre_cleared.every(c => constraint_is_homogeneous(c, is_state_var))) {
        const used_vars = new Set<string>()
        const collect_used = (e: RealExpr) => {
          if (e.tag === 'variable' && is_state_var(e.id)) used_vars.add(e.id)
          else if (e.tag === 'negative') collect_used(e.expr)
          else if (e.tag === 'plus' || e.tag === 'minus' || e.tag === 'multiply') { collect_used(e.left); collect_used(e.right) }
          else if (e.tag === 'divide') { collect_used(e.numerator); collect_used(e.denominator) }
          else if (e.tag === 'power') { collect_used(e.base); collect_used(e.exponent) }
          else if (e.tag === 'ite') { map_constraint(e.condition, sub => { collect_used(sub); return sub }); collect_used(e.then_expr); collect_used(e.else_expr) }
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
  const translated_cs = guarded_orig.map(c => map_constraint(map_constraint(c, e => trans_real(e, true)), e => simplify_real(e, positive_buckets)))
  const cleared_cs = translated_cs.map(c => map_constraint(clear_fractions(c, is_state_var), e => simplify_real(e, positive_buckets)))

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
        axiom_cs.push({ tag: regular || positive_buckets.has(v) ? 'greater_than' : 'greater_than_or_equal', left: { tag: 'variable', id: v }, right: lit_num(0) })
      }
      axiom_cs.push({ tag: regular || positive_buckets.has(elim) ? 'greater_than' : 'greater_than_or_equal', left: redef, right: lit_num(0) })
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

  const apply_subst = (e: RealExpr): RealExpr => subst_vars(e, id => subst.get(id))

  const build_smt = (logic: string, cs: Constraint[]): string => {
    const lines: string[] = [`(set-logic ${logic})`]
    for (const id of tt.variables.real) lines.push(`(declare-const ${real_variable_id(id)} Real)`)
    for (const v of kept_vars) lines.push(`(declare-const ${v.slice(1)} Real)`)
    for (const ax of axiom_cs) lines.push(`(assert ${emit_c(ax)})`)
    for (const eq of sep_eqs) lines.push(`(assert ${emit_c(map_constraint(eq, e => simplify_real(apply_subst(e), positive_buckets)))})`)
    for (const c of cs) lines.push(`(assert ${emit_c(map_constraint(c, e => simplify_real(apply_subst(e), positive_buckets)))})`)
    return lines.join('\n')
  }

  const is_linear = cleared_cs.every(constraint_is_linear) && sep_eqs.every(constraint_is_linear)
  const smt_base = build_smt('QF_NRA', translated_cs)
  const smt_cleared = build_smt('QF_NRA', cleared_cs)
  const smt_linear = is_linear ? build_smt('QF_LRA', cleared_cs) : undefined
  const lift_standard: ModelLift = {
    kind: 'reduced',
    cliques: lift_cliques_std,
    projective: false,
    separators: lift_separators,
  }

  // Projective scaling for single-clique problems with a known positive bucket:
  // (a) Strictly homogeneous constraints: fix one positive bucket to 1.
  // (b) Generalized projective scaling (when conditional probabilities appear
  //     alongside unconditional ones): translate Pr(X) -> sum(X) / sum(active_vars).
  let smt_proj: string | undefined
  let lift_proj: ModelLift | undefined
  if (clique_infos.length === 1 && active_vars.length > 1) {
    const pos_live = active_vars.find(v => positive_buckets.has(v))
    if (pos_live !== undefined) {
      const h_cs = guarded_orig.map(c => map_constraint(map_constraint(c, e => trans_real(e, false)), e => simplify_real(e, positive_buckets)))
      const h_cleared = h_cs.map(c => map_constraint(clear_fractions(c, is_state_var), e => simplify_real(e, positive_buckets)))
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
            case 'ite': return {
              tag: 'ite',
              condition: map_constraint(e.condition, trans_gen_proj),
              then_expr: trans_gen_proj(e.then_expr),
              else_expr: trans_gen_proj(e.else_expr),
            }
            default: return e
          }
        }
        const gp_cs = guarded_orig.map(c => map_constraint(map_constraint(c, trans_gen_proj), e => simplify_real(e, positive_buckets)))
        const gp_cleared = gp_cs.map(c => map_constraint(clear_fractions(c, is_state_var), e => simplify_real(e, positive_buckets)))
        if (gp_cleared.every(c => constraint_is_homogeneous(c, is_state_var))) {
          proj_cleared = gp_cleared
        }
      }

      if (proj_cleared !== undefined) {
        const lines: string[] = ['(set-logic QF_NRA)']
        for (const id of tt.variables.real) lines.push(`(declare-const ${real_variable_id(id)} Real)`)
        for (const v of active_vars) {
          if (v !== pos_live) lines.push(`(declare-const ${v.slice(1)} Real)`)
        }
        for (const v of active_vars) {
          if (v !== pos_live) {
            lines.push(`(assert ${emit_c({ tag: regular || positive_buckets.has(v) ? 'greater_than' : 'greater_than_or_equal', left: { tag: 'variable', id: v }, right: lit_num(0) })})`)
          }
        }
        const sub_one = (e: RealExpr): RealExpr => subst_vars(e, id => id === pos_live ? lit_num(1) : undefined)
        for (const c of proj_cleared) lines.push(`(assert ${emit_c(map_constraint(c, e => simplify_real(sub_one(e), positive_buckets)))})`)
        smt_proj = lines.join('\n')
        const info = clique_infos[0]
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
    smt_base,
    smt_cleared,
    smt_linear,
    lift_standard,
    smt_proj,
    lift_proj,
  }
}

// Generalized projective encoding for a single regular classical clique with conditional probabilities.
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
    else if (e.tag === 'ite') { scan_c(e.condition); scan_r(e.then_expr); scan_r(e.else_expr) }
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
      case 'ite': return { tag: 'ite', condition: map_constraint(e.condition, trans_r), then_expr: trans_r(e.then_expr), else_expr: trans_r(e.else_expr) }
      default: return e
    }
  }
  const guarded = constraints.map(c => guard_div0_conditions_in_constraint(c)).map(c => map_constraint(c, trans_r))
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
  if (source !== undefined) {
    const s = source.trim()
    if (/^\d+$/.test(s)) return { num: BigInt(s), den: 1n }
    const dec = /^(\d+)\.(\d+)$/.exec(s)
    if (dec) return norm_rat(BigInt(dec[1] + dec[2]), 10n ** BigInt(dec[2].length))
    return undefined
  }
  if (Number.isInteger(value) && Number.isSafeInteger(value)) {
    return { num: BigInt(value), den: 1n }
  }
  return undefined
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

/**
 * Builds the complete exact solver plan for a classical problem.
 */
export const build_solver_plan = (tt: TruthTable, constraints: Constraint[], regular: boolean, states_smtlib: string): SolverPlan => {
  if (tt.n_letters() === 0) {
    return { instant_unsat: false, attempts: [], fallback_smtlib: states_smtlib, fallback_lift: { kind: 'direct' } }
  }

  let red: ReducedEncoding | undefined
  try {
    red = build_reduced(tt, constraints, regular)
  } catch (error) {
    console.error('Unable to build reduced solver input', error)
    red = undefined
  }

  if (red?.instant_unsat) {
    return { instant_unsat: true, attempts: [], fallback_smtlib: states_smtlib, fallback_lift: { kind: 'direct' } }
  }

  // 1. Pure linear fast path (QF_LRA): exact and complete with full budget.
  if (red?.is_linear && red.smt_linear !== undefined) {
    return {
      instant_unsat: false,
      attempts: [{
        smtlib: red.smt_linear,
        strategy: { tactic: 'qflra' },
        ms: 1000,
        accept: 'both',
        lift: red.lift_standard,
        full_budget: true,
      }],
      fallback_smtlib: red.smt_cleared,
      fallback_lift: red.lift_standard,
    }
  }

  const attempts: PlannedAttempt[] = []
  const structural_shrink = red !== undefined && (red.clique_count > 1 || red.bucket_count < red.original_states)
  const shrank = red !== undefined && red.active_count < red.original_states

  // Sound unsat-only sum-sign case split for top-level sums/averages of ratios.
  const sum_sign_branch_groups: string[][] = []
  for (const branch_constraints of build_sum_sign_branch_sets(constraints)) {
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
      branch_smts.push(red_b?.smt_proj ?? red_b?.smt_cleared ?? build_states_smt(tt, bc, regular))
    }
    if (all_instant_unsat) {
      return { instant_unsat: true, attempts: [], fallback_smtlib: states_smtlib, fallback_lift: { kind: 'direct' } }
    }
    sum_sign_branch_groups.push(branch_smts)
    attempts.push({
      smtlib: branch_smts[0],
      unsat_branches: branch_smts,
      strategy: { tactic: 'pre-nlsat', params: { variable_ordering_strategy: 1 } },
      ms: 300,
      accept: 'unsat-only',
    })
  }

  const try_solver_input = (reg: boolean, kind: SolverInputKind): string | undefined => {
    try {
      return solver_input(tt, constraints, reg, kind)
    } catch (error) {
      console.error(`Unable to build the ${kind} solver input`, error)
      return undefined
    }
  }

  // 2. Structural shrinkage (clique decomposition or coarsest partition): reduced encodings first.
  if (red !== undefined && structural_shrink) {
    if (red.smt_proj !== undefined && red.lift_proj !== undefined) {
      attempts.push({ smtlib: red.smt_proj, strategy: { tactic: 'pre-nlsat', params: { variable_ordering_strategy: 1 } }, ms: 120, lift: red.lift_proj })
    }
    attempts.push({ smtlib: red.smt_cleared, strategy: { tactic: 'default' }, ms: 200, lift: red.lift_standard })
    attempts.push({ smtlib: red.smt_base, strategy: { tactic: 'default' }, ms: 150, lift: red.lift_standard })
    attempts.push({ smtlib: red.smt_cleared, strategy: { tactic: 'pre-nlsat', params: { lws: false } }, ms: 250, lift: red.lift_standard })
    attempts.push({ smtlib: red.smt_cleared, strategy: { tactic: 'pre-nlsat', params: { variable_ordering_strategy: 1 } }, ms: 250, lift: red.lift_standard })
  } else if (red?.smt_proj !== undefined && red.lift_proj !== undefined) {
    attempts.push({ smtlib: red.smt_proj, strategy: { tactic: 'pre-nlsat', params: { variable_ordering_strategy: 1 } }, ms: 100, lift: red.lift_proj })
  }

  // 3. Fast term-coordinate slices.
  const terms = try_solver_input(regular, 'terms')
  const terms_cleared = try_solver_input(regular, 'terms_cleared')
  if (terms !== undefined) {
    attempts.push({ smtlib: terms, strategy: { tactic: 'default' }, ms: 200 })
    attempts.push({ smtlib: terms, strategy: { tactic: 'qfnra-nlsat', params: { reorder: false } }, ms: 200 })
    attempts.push({ smtlib: terms, strategy: { tactic: 'pre-nlsat', params: { variable_ordering_strategy: 2 } }, ms: 250 })
  }

  // Zero-only shrinkage (e.g. Wason theorems where Pr(B | H & R) = 1 zeroes one state).
  if (red !== undefined && !structural_shrink && shrank) {
    attempts.push({ smtlib: red.smt_base, strategy: { tactic: 'default' }, ms: 150, lift: red.lift_standard })
    attempts.push({ smtlib: red.smt_cleared, strategy: { tactic: 'pre-nlsat', params: { variable_ordering_strategy: 1 } }, ms: 300, lift: red.lift_standard })
  }

  // 4. Generalized projective scaling for conditional-heavy Regular problems.
  if (!shrank && red?.smt_proj === undefined) {
    const gen_proj = build_gen_proj(tt, constraints, regular)
    if (gen_proj !== undefined) {
      attempts.push({ smtlib: gen_proj.smtlib, strategy: { tactic: 'default' }, ms: 150, lift: gen_proj.lift })
    }
  }

  // Deeper sum-sign case split (e.g., non-regular coherence theorems), bounded by
  // a share of remaining time so earlier attempts are never starved.
  for (const branch_smts of sum_sign_branch_groups) {
    attempts.push({
      smtlib: branch_smts[0],
      unsat_branches: branch_smts,
      strategy: { tactic: 'pre-nlsat', params: { variable_ordering_strategy: 1 } },
      ms: 9000,
      remaining_share: 0.25,
      accept: 'unsat-only',
    })
  }

  // 5. Raw states/vos1 + sound one-sided monotonicity shortcuts.
  attempts.push({ smtlib: states_smtlib, strategy: { tactic: 'qfnra-nlsat', params: { variable_ordering_strategy: 1 } }, ms: 200 })
  if (regular) {
    const non_reg_states = build_states_smt(tt, constraints, false)
    attempts.push({ smtlib: non_reg_states, strategy: { tactic: 'qfnra-nlsat', params: { variable_ordering_strategy: 1 } }, ms: 200, accept: 'unsat-only' })
  } else {
    const reg_terms = try_solver_input(true, 'terms')
    if (reg_terms !== undefined) {
      attempts.push({ smtlib: reg_terms, strategy: { tactic: 'pre-nlsat', params: { variable_ordering_strategy: 2 } }, ms: 250, accept: 'sat-only' })
    }
  }

  // 6. Complementary raw vos2, smt, and terms_cleared slices.
  if (terms !== undefined) {
    attempts.push({ smtlib: terms, strategy: { tactic: 'qfnra-nlsat', params: { variable_ordering_strategy: 2 } }, ms: 800 })
    attempts.push({ smtlib: terms, strategy: { tactic: 'smt' }, ms: 250 })
  }
  if (terms_cleared !== undefined) {
    attempts.push({ smtlib: terms_cleared, strategy: { tactic: 'default' }, ms: 500 })
  }

  // 7. Longer slices for genuinely hard problems.
  if (red !== undefined && structural_shrink) {
    attempts.push({ smtlib: red.smt_cleared, strategy: { tactic: 'default' }, ms: 2000, lift: red.lift_standard })
  }
  attempts.push({ smtlib: states_smtlib, strategy: { tactic: 'qfnra-nlsat', params: { variable_ordering_strategy: 1 } }, ms: 2000 })
  if (terms_cleared !== undefined) {
    attempts.push({ smtlib: terms_cleared, strategy: { tactic: 'default' }, ms: 2000 })
  }

  return {
    instant_unsat: false,
    attempts,
    fallback_smtlib: red !== undefined && structural_shrink ? red.smt_cleared : states_smtlib,
    fallback_lift: red !== undefined && structural_shrink ? red.lift_standard : { kind: 'direct' },
  }
}

// ---------- trivalent (ERS & CCK) structural reductions ----------
const digit_for_triv_value = (v: CCKTruthValue, base: 2 | 3): number =>
  base === 2 ? (v === 1 ? 0 : 1) : (v === 1 ? 0 : v === 0.5 ? 1 : 2)

const triv_value_for_digit = (d: number, base: 2 | 3): CCKTruthValue =>
  base === 2 ? (d === 0 ? 1 : 0) : (d === 0 ? 1 : d === 1 ? 0.5 : 0)

const triv_sig_char = (v: CCKTruthValue): string =>
  v === 1 ? '1' : v === 0 ? '0' : 'N'

const build_trivalent_reduced = (
  mode: TrivalentMode,
  tt: TruthTable,
  constraints: Constraint[],
  regular: boolean,
): ReducedEncoding => {
  const base: 2 | 3 = mode === 'cck' ? 3 : 2
  const eval_triv = (get: (l: Letter) => CCKTruthValue, s: Sentence): CCKTruthValue =>
    mode === 'cck'
      ? evaluate_cck_sentence(get, s)
      : evaluate_cooper_sentence((l) => get(l) === 1, s)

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
  const collect_ev_real = (e: RealExpr) => {
    switch (e.tag) {
      case 'probability': add_event(find_clique(e.arg), e.arg); break
      case 'given_probability': {
        const cond = sentence_builder.imp(e.given, e.arg)
        add_event(find_clique(cond), cond)
        break
      }
      case 'negative': collect_ev_real(e.expr); break
      case 'power': collect_ev_real(e.base); collect_ev_real(e.exponent); break
      case 'divide': collect_ev_real(e.numerator); collect_ev_real(e.denominator); break
      case 'plus': case 'minus': case 'multiply': collect_ev_real(e.left); collect_ev_real(e.right); break
      case 'ite': collect_ev_c(e.condition); collect_ev_real(e.then_expr); collect_ev_real(e.else_expr); break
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

  type TrivCliqueInfo = {
    letters: Letter[]
    letter_idx: Map<string, number>
    powers: number[]
    n_states: number
    buckets: number[][]
    local_state_to_bucket: number[]
    orig_state_to_bucket: number[]
    var_names: string[]
  }

  const n_orig = tt.n_states()
  const clique_infos: TrivCliqueInfo[] = tree.cliques.map((letters, ci) => {
    const k = letters.length
    const n_states = Math.pow(base, k)
    const letter_idx = new Map<string, number>()
    letters.forEach((l, idx) => letter_idx.set(letter_string(l), idx))
    const powers = letters.map((_, idx) => Math.pow(base, k - 1 - idx))
    const evs = clique_events[ci]
    const sig_map = new Map<string, number>()
    const buckets: number[][] = []
    const local_state_to_bucket: number[] = new Array<number>(n_states)

    for (let s = 0; s < n_states; s++) {
      const get_val = (l: Letter): CCKTruthValue => {
        const idx = letter_idx.get(letter_string(l))!
        const digit = Math.floor(s / powers[idx]) % base
        return triv_value_for_digit(digit, base)
      }
      const sig = evs.map(ev => triv_sig_char(eval_triv(get_val, ev))).join('')
      let bi = sig_map.get(sig)
      if (bi === undefined) {
        bi = buckets.length
        sig_map.set(sig, bi)
        buckets.push([])
      }
      buckets[bi].push(s)
      local_state_to_bucket[s] = bi
    }

    const orig_state_to_bucket: number[] = new Array<number>(n_orig)
    for (let oi = 0; oi < n_orig; oi++) {
      let local_s = 0
      for (let idx = 0; idx < k; idx++) {
        const tv = mode === 'cck'
          ? table_truth_value(tt, letters[idx], oi)
          : (tt.letter_value_from_index(letters[idx], oi) ? 1 : 0)
        local_s += digit_for_triv_value(tv, base) * powers[idx]
      }
      orig_state_to_bucket[oi] = local_state_to_bucket[local_s]
    }

    const var_names = buckets.map((_, bi) => `@b_${ci}_${bi}`)
    return { letters, letter_idx, powers, n_states, buckets, local_state_to_bucket, orig_state_to_bucket, var_names }
  })

  const sentence_value_buckets = (ci: number, s: Sentence): { true_bs: number[], false_bs: number[], classical_bs: number[] } => {
    const info = clique_infos[ci]
    const true_hit = new Set<number>()
    const false_hit = new Set<number>()
    for (let st = 0; st < info.n_states; st++) {
      const get_val = (l: Letter): CCKTruthValue => {
        const idx = info.letter_idx.get(letter_string(l))!
        const digit = Math.floor(st / info.powers[idx]) % base
        return triv_value_for_digit(digit, base)
      }
      const v = eval_triv(get_val, s)
      const bi = info.local_state_to_bucket[st]
      if (v === 1) true_hit.add(bi)
      else if (v === 0) false_hit.add(bi)
    }
    const true_bs = [...true_hit].sort((a, b) => a - b)
    const false_bs = [...false_hit].sort((a, b) => a - b)
    const classical_bs = [...new Set([...true_bs, ...false_bs])].sort((a, b) => a - b)
    return { true_bs, false_bs, classical_bs }
  }

  // Buckets matching a separator assignment sid in {0 .. B^m - 1}.
  const sep_matching_buckets = (ci: number, sep: Letter[], sid: number): number[] => {
    const info = clique_infos[ci]
    const m = sep.length
    const sep_powers = sep.map((_, j) => Math.pow(base, m - 1 - j))
    const target_digits = sep.map((_, j) => Math.floor(sid / sep_powers[j]) % base)
    const sep_clique_idxs = sep.map(l => info.letter_idx.get(letter_string(l))!)
    const hit = new Set<number>()
    for (let st = 0; st < info.n_states; st++) {
      let ok = true
      for (let j = 0; j < m; j++) {
        const idx = sep_clique_idxs[j]
        if (Math.floor(st / info.powers[idx]) % base !== target_digits[j]) { ok = false; break }
      }
      if (ok) hit.add(info.local_state_to_bucket[st])
    }
    return [...hit].sort((a, b) => a - b)
  }

  // Sound zero/positive propagation from top-level asserted conjunctions.
  // In trivalent semantics (both ERS and CCK):
  //   - Pr(phi) = 0  ==> sum(T(phi)) = 0 AND sum(F(phi)) > 0
  //   - Pr(phi) = 1  ==> sum(F(phi)) = 0 (void states are NOT forced to 0!)
  //   - Pr(phi) < 1  ==> sum(F(phi)) > 0
  const zero_buckets = new Set<string>()
  const positive_buckets = new Set<string>()
  const all_bucket_vars: string[] = []
  clique_infos.forEach(info => info.var_names.forEach(v => all_bucket_vars.push(v)))
  if (regular) all_bucket_vars.forEach(v => positive_buckets.add(v))

  const top_level = constraints.flatMap(extract_top_level)

  const pr_sentence = (e: RealExpr): Sentence | undefined =>
    e.tag === 'probability' ? e.arg
      : e.tag === 'given_probability' ? sentence_builder.imp(e.given, e.arg)
        : undefined

  const mark_triv_zero_one = (e: RealExpr, val: 0 | 1) => {
    const s = pr_sentence(e)
    if (s === undefined) return
    const ci = find_clique(s)
    const { true_bs, false_bs } = sentence_value_buckets(ci, s)
    if (val === 0) {
      true_bs.forEach(bi => zero_buckets.add(clique_infos[ci].var_names[bi]))
      if (false_bs.length === 1) positive_buckets.add(clique_infos[ci].var_names[false_bs[0]])
    } else {
      false_bs.forEach(bi => zero_buckets.add(clique_infos[ci].var_names[bi]))
    }
  }

  const mark_triv_lt_one = (e: RealExpr) => {
    const s = pr_sentence(e)
    if (s === undefined) return
    const ci = find_clique(s)
    const { false_bs } = sentence_value_buckets(ci, s)
    if (false_bs.length === 1) positive_buckets.add(clique_infos[ci].var_names[false_bs[0]])
  }

  for (const c of top_level) {
    if (c.tag === 'equal') {
      if (c.right.tag === 'literal' && (c.right.value === 0 || c.right.value === 1)) mark_triv_zero_one(c.left, c.right.value)
      if (c.left.tag === 'literal' && (c.left.value === 0 || c.left.value === 1)) mark_triv_zero_one(c.right, c.left.value)
    } else if (c.tag === 'less_than_or_equal') {
      if (c.right.tag === 'literal' && c.right.value === 0) mark_triv_zero_one(c.left, 0)
      if (c.left.tag === 'literal' && c.left.value === 1) mark_triv_zero_one(c.right, 1)
    } else if (c.tag === 'greater_than_or_equal') {
      if (c.right.tag === 'literal' && c.right.value === 1) mark_triv_zero_one(c.left, 1)
      if (c.left.tag === 'literal' && c.left.value === 0) mark_triv_zero_one(c.right, 0)
    } else if (c.tag === 'less_than') {
      if (c.right.tag === 'literal' && c.right.value === 1) mark_triv_lt_one(c.left)
    } else if (c.tag === 'greater_than') {
      if (c.left.tag === 'literal' && c.left.value === 1) mark_triv_lt_one(c.right)
    }
  }

  // Propagate forced zeros across junction-tree separators over all B^m assignments.
  let changed = true
  while (changed) {
    changed = false
    for (const e of tree.edges) {
      const n_sep = Math.pow(base, e.sep.length)
      for (let sid = 0; sid < n_sep; sid++) {
        const ba = sep_matching_buckets(e.a, e.sep, sid).map(bi => clique_infos[e.a].var_names[bi])
        const bb = sep_matching_buckets(e.b, e.sep, sid).map(bi => clique_infos[e.b].var_names[bi])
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

  const active_vars = all_bucket_vars.filter(v => !zero_buckets.has(v))
  const is_state_var = (id: string) => id.startsWith('@b_')

  const sum_vars = (vars: string[]): RealExpr => {
    const live = vars.filter(v => !zero_buckets.has(v))
    if (live.length === 0) return lit_num(0)
    return live.map<RealExpr>(v => ({ tag: 'variable', id: v })).reduce((a, b) => ({ tag: 'plus', left: a, right: b }))
  }

  const trans_triv_prob = (s: Sentence, collapse_full_clique: boolean): RealExpr => {
    const ci = find_clique(s)
    const { true_bs, classical_bs } = sentence_value_buckets(ci, s)
    const live_in_clique = clique_infos[ci].var_names.filter(v => !zero_buckets.has(v))
    const live_true = true_bs.map(bi => clique_infos[ci].var_names[bi]).filter(v => !zero_buckets.has(v))
    const live_classical = classical_bs.map(bi => clique_infos[ci].var_names[bi]).filter(v => !zero_buckets.has(v))

    // Empty classical mass -> totalized probability is 1.
    if (live_classical.length === 0) return lit_num(1)

    // Full-clique classical mass -> denominator is identically 1 (sum of all live buckets in clique).
    if (collapse_full_clique) {
      const classical_set = new Set(live_classical)
      if (live_in_clique.length > 0 && live_in_clique.every(v => classical_set.has(v))) {
        if (live_true.length === 0) return lit_num(0)
        if (live_true.length === live_in_clique.length) return lit_num(1)
        return sum_vars(live_true)
      }
    }

    const num = sum_vars(live_true)
    const den = sum_vars(live_classical)
    // When den is guaranteed strictly positive (always under Regularity), drop the ite branch!
    if (strictly_positive_expr(den, positive_buckets)) {
      if (live_true.length === 0) return lit_num(0)
      if (live_true.length === live_classical.length) return lit_num(1)
      return { tag: 'divide', numerator: num, denominator: den }
    }

    return {
      tag: 'ite',
      condition: { tag: 'equal', left: den, right: lit_num(0) },
      then_expr: lit_num(1),
      else_expr: { tag: 'divide', numerator: num, denominator: den },
    }
  }

  const trans_real = (e: RealExpr, collapse_full_clique: boolean): RealExpr => {
    switch (e.tag) {
      case 'literal': case 'variable': return e
      case 'probability': return trans_triv_prob(e.arg, collapse_full_clique)
      case 'given_probability': return trans_triv_prob(sentence_builder.imp(e.given, e.arg), collapse_full_clique)
      case 'negative': return { tag: 'negative', expr: trans_real(e.expr, collapse_full_clique) }
      case 'plus': case 'minus': case 'multiply':
        return { tag: e.tag, left: trans_real(e.left, collapse_full_clique), right: trans_real(e.right, collapse_full_clique) }
      case 'divide': return { tag: 'divide', numerator: trans_real(e.numerator, collapse_full_clique), denominator: trans_real(e.denominator, collapse_full_clique) }
      case 'power': return { tag: 'power', base: trans_real(e.base, collapse_full_clique), exponent: trans_real(e.exponent, collapse_full_clique) }
      case 'ite': return {
        tag: 'ite',
        condition: map_constraint(e.condition, sub => trans_real(sub, collapse_full_clique)),
        then_expr: trans_real(e.then_expr, collapse_full_clique),
        else_expr: trans_real(e.else_expr, collapse_full_clique),
      }
      default: return e
    }
  }

  // IMPORTANT: in trivalent semantics, translate FIRST (totalizing Pr(B|A) to Pr(A->B)),
  // THEN apply guard_div0_conditions_in_constraint so user divisions/negative powers are guarded.
  const translated_cs = constraints
    .map(c => map_constraint(c, e => trans_real(e, true)))
    .map(c => guard_div0_conditions_in_constraint(c))
    .map(c => map_constraint(c, e => simplify_real(e, positive_buckets)))
  const cleared_cs = translated_cs.map(c => map_constraint(clear_fractions(c, is_state_var), e => simplify_real(e, positive_buckets)))

  // Separator consistency equalities and lift metadata (base B).
  const sep_eqs: Constraint[] = []
  const lift_separators: Array<{ clique_a: number, state_to_sep_id: number[], sep_buckets: number[][] }> = []
  for (const e of tree.edges) {
    const m = e.sep.length
    const n_sep = Math.pow(base, m)
    const sep_powers = e.sep.map((_, j) => Math.pow(base, m - 1 - j))
    const sep_buckets: number[][] = []
    for (let sid = 0; sid < n_sep; sid++) {
      const ba_idx = sep_matching_buckets(e.a, e.sep, sid)
      sep_buckets.push(ba_idx)
      if (sid < n_sep - 1) {
        const va = ba_idx.map(bi => clique_infos[e.a].var_names[bi])
        const vb = sep_matching_buckets(e.b, e.sep, sid).map(bi => clique_infos[e.b].var_names[bi])
        sep_eqs.push({ tag: 'equal', left: sum_vars(va), right: sum_vars(vb) })
      }
    }
    const state_to_sep_id: number[] = new Array<number>(n_orig)
    for (let oi = 0; oi < n_orig; oi++) {
      let sid = 0
      for (let j = 0; j < m; j++) {
        const tv = mode === 'cck'
          ? table_truth_value(tt, e.sep[j], oi)
          : (tt.letter_value_from_index(e.sep[j], oi) ? 1 : 0)
        sid += digit_for_triv_value(tv, base) * sep_powers[j]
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
        axiom_cs.push({ tag: regular || positive_buckets.has(v) ? 'greater_than' : 'greater_than_or_equal', left: { tag: 'variable', id: v }, right: lit_num(0) })
      }
      axiom_cs.push({ tag: regular || positive_buckets.has(elim) ? 'greater_than' : 'greater_than_or_equal', left: redef, right: lit_num(0) })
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

  const apply_subst = (e: RealExpr): RealExpr => subst_vars(e, id => subst.get(id))

  const build_smt = (logic: string, cs: Constraint[]): string => {
    const lines: string[] = [`(set-logic ${logic})`]
    for (const id of tt.variables.real) lines.push(`(declare-const ${real_variable_id(id)} Real)`)
    for (const v of kept_vars) lines.push(`(declare-const ${v.slice(1)} Real)`)
    for (const ax of axiom_cs) lines.push(`(assert ${emit_c(ax)})`)
    for (const eq of sep_eqs) lines.push(`(assert ${emit_c(map_constraint(eq, e => simplify_real(apply_subst(e), positive_buckets)))})`)
    for (const c of cs) lines.push(`(assert ${emit_c(map_constraint(c, e => simplify_real(apply_subst(e), positive_buckets)))})`)
    return lines.join('\n')
  }

  const is_linear = cleared_cs.every(constraint_is_linear) && sep_eqs.every(constraint_is_linear)
  const smt_base = build_smt('QF_NRA', translated_cs)
  const smt_cleared = build_smt('QF_NRA', cleared_cs)
  const smt_linear = is_linear ? build_smt('QF_LRA', cleared_cs) : undefined
  const lift_standard: ModelLift = {
    kind: 'reduced',
    cliques: lift_cliques_std,
    projective: false,
    separators: lift_separators,
  }

  // Strictly homogeneous single-clique projective scaling.
  let smt_proj: string | undefined
  let lift_proj: ModelLift | undefined
  if (clique_infos.length === 1 && active_vars.length > 1) {
    const h_cs = constraints
      .map(c => map_constraint(c, e => trans_real(e, false)))
      .map(c => guard_div0_conditions_in_constraint(c))
      .map(c => map_constraint(c, e => simplify_real(e, positive_buckets)))
    const h_cleared = h_cs.map(c => map_constraint(clear_fractions(c, is_state_var), e => simplify_real(e, positive_buckets)))
    const pos_live = active_vars.find(v => positive_buckets.has(v))
    if (pos_live !== undefined && h_cleared.every(c => constraint_is_homogeneous(c, is_state_var))) {
      const lines: string[] = ['(set-logic QF_NRA)']
      for (const id of tt.variables.real) lines.push(`(declare-const ${real_variable_id(id)} Real)`)
      for (const v of active_vars) {
        if (v !== pos_live) lines.push(`(declare-const ${v.slice(1)} Real)`)
      }
      for (const v of active_vars) {
        if (v !== pos_live) {
          lines.push(`(assert ${emit_c({ tag: regular || positive_buckets.has(v) ? 'greater_than' : 'greater_than_or_equal', left: { tag: 'variable', id: v }, right: lit_num(0) })})`)
        }
      }
      const sub_one = (e: RealExpr): RealExpr => subst_vars(e, id => id === pos_live ? lit_num(1) : undefined)
      for (const c of h_cleared) lines.push(`(assert ${emit_c(map_constraint(c, e => simplify_real(sub_one(e), positive_buckets)))})`)
      smt_proj = lines.join('\n')
      const info = clique_infos[0]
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
    smt_base,
    smt_cleared,
    smt_linear,
    lift_standard,
    smt_proj,
    lift_proj,
  }
}

const build_trivalent_states_smt = (mode: TrivalentMode, tt: TruthTable, constraints: Constraint[], regular: boolean): string => {
  const translated = mode === 'cck'
    ? translate_constraints_cck(tt, constraints)
    : translate_constraints_cooper(tt, constraints)
  const elim = tt.n_states() - 1
  const enriched = enrich_constraints(tt, elim, regular, translated)
  const [, eliminated] = eliminate_state_variable_index(tt.n_states(), elim, enriched)
  return constraints_to_smtlib_lines(tt, elim, eliminated).map(s => s_to_string(s, false)).join('\n')
}

/**
 * Builds the complete exact solver plan for a trivalent (ERS or CCK) problem.
 */
export const build_trivalent_solver_plan = (
  mode: TrivalentMode,
  tt: TruthTable,
  constraints: Constraint[],
  regular: boolean,
  states_smtlib: string,
): SolverPlan => {
  if (tt.n_letters() === 0) {
    return { instant_unsat: false, attempts: [], fallback_smtlib: states_smtlib, fallback_lift: { kind: 'direct' } }
  }

  let red: ReducedEncoding | undefined
  try {
    red = build_trivalent_reduced(mode, tt, constraints, regular)
  } catch (error) {
    console.error(`Unable to build reduced ${mode} solver input`, error)
    red = undefined
  }

  if (red?.instant_unsat) {
    return { instant_unsat: true, attempts: [], fallback_smtlib: states_smtlib, fallback_lift: { kind: 'direct' } }
  }

  // 1. Pure linear fast path (QF_LRA): exact and complete with full budget.
  if (red?.is_linear && red.smt_linear !== undefined) {
    return {
      instant_unsat: false,
      attempts: [{
        smtlib: red.smt_linear,
        strategy: { tactic: 'qflra' },
        ms: 1000,
        accept: 'both',
        lift: red.lift_standard,
        full_budget: true,
      }],
      fallback_smtlib: red.smt_cleared,
      fallback_lift: red.lift_standard,
    }
  }

  const attempts: PlannedAttempt[] = []
  const structural_shrink = red !== undefined && (red.clique_count > 1 || red.bucket_count < red.original_states)
  const shrank = red !== undefined && red.active_count < red.original_states

  // Sound unsat-only sum-sign case split for top-level sums/averages of ratios.
  const triv_sum_sign_groups: string[][] = []
  for (const branch_constraints of build_sum_sign_branch_sets(constraints)) {
    const branch_smts: string[] = []
    let all_instant_unsat = true
    for (const bc of branch_constraints) {
      let red_b: ReducedEncoding | undefined
      try {
        red_b = build_trivalent_reduced(mode, tt, bc, regular)
      } catch {
        red_b = undefined
      }
      if (red_b?.instant_unsat) continue
      all_instant_unsat = false
      branch_smts.push(red_b?.smt_proj ?? red_b?.smt_cleared ?? build_trivalent_states_smt(mode, tt, bc, regular))
    }
    if (all_instant_unsat) {
      return { instant_unsat: true, attempts: [], fallback_smtlib: states_smtlib, fallback_lift: { kind: 'direct' } }
    }
    triv_sum_sign_groups.push(branch_smts)
    attempts.push({
      smtlib: branch_smts[0],
      unsat_branches: branch_smts,
      strategy: { tactic: 'pre-nlsat', params: { variable_ordering_strategy: 1 } },
      ms: 300,
      accept: 'unsat-only',
    })
  }

  // 2. Under non-Regular, probe the ite-free Regular encoding first (sat-only):
  //    every Regular model is a valid non-Regular model, and Regular eliminates
  //    every trivalent ite branch, often making the probe linear (QF_LRA) or
  //    much simpler polynomial arithmetic.
  if (!regular) {
    let reg_red: ReducedEncoding | undefined
    try {
      reg_red = build_trivalent_reduced(mode, tt, constraints, true)
    } catch {
      reg_red = undefined
    }
    if (reg_red !== undefined && !reg_red.instant_unsat) {
      if (reg_red.is_linear && reg_red.smt_linear !== undefined) {
        attempts.push({ smtlib: reg_red.smt_linear, strategy: { tactic: 'qflra' }, ms: 200, accept: 'sat-only', lift: reg_red.lift_standard })
      } else {
        if (reg_red.smt_proj !== undefined && reg_red.lift_proj !== undefined) {
          attempts.push({ smtlib: reg_red.smt_proj, strategy: { tactic: 'pre-nlsat', params: { variable_ordering_strategy: 1 } }, ms: 150, accept: 'sat-only', lift: reg_red.lift_proj })
        }
        attempts.push({ smtlib: reg_red.smt_cleared, strategy: { tactic: 'default' }, ms: 200, accept: 'sat-only', lift: reg_red.lift_standard })
        attempts.push({ smtlib: reg_red.smt_cleared, strategy: { tactic: 'pre-nlsat', params: { variable_ordering_strategy: 1 } }, ms: 250, accept: 'sat-only', lift: reg_red.lift_standard })
      }
    }
  }

  // 3. Reduced / ite-eliminated encodings.
  if (red !== undefined) {
    if (red.smt_proj !== undefined && red.lift_proj !== undefined) {
      attempts.push({ smtlib: red.smt_proj, strategy: { tactic: 'pre-nlsat', params: { variable_ordering_strategy: 1 } }, ms: 150, lift: red.lift_proj })
    }
    attempts.push({ smtlib: red.smt_cleared, strategy: { tactic: 'default' }, ms: 250, lift: red.lift_standard })
    if (red.smt_base !== red.smt_cleared) {
      attempts.push({ smtlib: red.smt_base, strategy: { tactic: 'default' }, ms: 150, lift: red.lift_standard })
    }
    attempts.push({ smtlib: red.smt_cleared, strategy: { tactic: 'pre-nlsat', params: { variable_ordering_strategy: 1 } }, ms: 300, lift: red.lift_standard })
    attempts.push({ smtlib: red.smt_cleared, strategy: { tactic: 'pre-nlsat', params: { variable_ordering_strategy: 2 } }, ms: 300, lift: red.lift_standard })
    attempts.push({ smtlib: red.smt_cleared, strategy: { tactic: 'pre-nlsat', params: { lws: false } }, ms: 250, lift: red.lift_standard })
  }

  // 4. Sound one-sided unsat-only shortcut under Regular.
  for (const branch_smts of triv_sum_sign_groups) {
    attempts.push({
      smtlib: branch_smts[0],
      unsat_branches: branch_smts,
      strategy: { tactic: 'pre-nlsat', params: { variable_ordering_strategy: 1 } },
      ms: 9000,
      remaining_share: 0.25,
      accept: 'unsat-only',
    })
  }
  if (regular) {
    let non_reg_smt: string | undefined
    let non_reg_lift: ModelLift = { kind: 'direct' }
    if (structural_shrink) {
      try {
        const nr = build_trivalent_reduced(mode, tt, constraints, false)
        non_reg_smt = nr.smt_cleared
        non_reg_lift = nr.lift_standard
      } catch {
        non_reg_smt = undefined
      }
    }
    if (non_reg_smt === undefined) non_reg_smt = build_trivalent_states_smt(mode, tt, constraints, false)
    attempts.push({ smtlib: non_reg_smt, strategy: { tactic: 'qfnra-nlsat', params: { variable_ordering_strategy: 1 } }, ms: 200, accept: 'unsat-only', lift: non_reg_lift })
  }

  // 5. Longer complementary slices on reduced or raw states.
  if (red !== undefined && (structural_shrink || shrank || regular)) {
    attempts.push({ smtlib: red.smt_cleared, strategy: { tactic: 'qfnra-nlsat', params: { variable_ordering_strategy: 1 } }, ms: 1500, lift: red.lift_standard })
    attempts.push({ smtlib: red.smt_cleared, strategy: { tactic: 'default' }, ms: 2000, lift: red.lift_standard })
  } else {
    attempts.push({ smtlib: states_smtlib, strategy: { tactic: 'qfnra-nlsat', params: { variable_ordering_strategy: 1 } }, ms: 1500 })
  }

  const use_reduced_fallback = red !== undefined && (structural_shrink || shrank || regular)
  return {
    instant_unsat: false,
    attempts,
    fallback_smtlib: use_reduced_fallback ? red!.smt_cleared : states_smtlib,
    fallback_lift: use_reduced_fallback ? red!.lift_standard : { kind: 'direct' },
  }
}

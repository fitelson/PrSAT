// Exact structural reductions and Z3 5.5.0 portfolio plan for TwistPrSAT
// (six-valued LET_K+ probability satisfiability).
//
// Before falling back to the full 6^N state-variable encoding, a solve builds
// exact reformulations (and 100%-sound one-sided monotonicity shortcuts):
//   1. Junction-tree (chordal clique) decomposition across letter co-occurrence
//      clusters over the 6-valued alphabet {T, t, b, f, F, n}.
//   2. Coarsest distinguishing partition (quotient sigma-algebra) per clique,
//      merging local states indistinguishable on every event's designatedness
//      and on every separator letter's exact 6-valued assignment.
//   3. Top-level zero/positive-state propagation (using exact LET_K+
//      designatedness rather than classical complementation) and sound constant
//      folding.
//   4. Pure linear fast path (QF_LRA) when cleared constraints have degree <= 1.
//   5. Projective scaling when a strictly positive bucket is known and
//      constraints are homogeneous.
//   6. Preprocessed Z3 5.5.0 nlsat tactic pipelines and one-sided Regularity
//      shortcuts.
// Every SAT model from a reduced or projective input is lifted exactly back to
// all 6^N original states (preserving Regularity a_i > 0 and exact algebraic
// irrationals).
import {
  constraint_to_smtlib,
  constraints_to_smtlib_lines,
  eliminate_state_variable_index,
  enrich_constraints,
  guard_div0_conditions_in_constraint,
  letter_string,
  real_variable_id,
  TruthTable,
} from './pr_sat'
import {
  evaluate_letk_sentence,
  LETK_VALUES,
  letk_designated,
  table_letk_value,
  translate_constraints_letk,
  type LETKTruthValue,
} from './letk'
import { s_to_string } from './s'
import type { PrSat, SentenceMap } from './types'

type Sentence = PrSat['Sentence']
type RealExpr = PrSat['RealExpr']
type Constraint = PrSat['Constraint']
type Letter = SentenceMap['letter']

export type SolverStrategy =
  | { tactic: 'qflra' }
  | { tactic: 'default' }
  | { tactic: 'qfnra-nlsat', params?: Record<string, number | boolean> }
  | { tactic: 'pre-nlsat', params?: Record<string, number | boolean> }
  | { tactic: 'smt' }

export type AttemptAccept = 'both' | 'sat-only' | 'unsat-only'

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
      state_to_bucket: number[]
      bucket_sizes: number[]
      bucket_exprs: ReducedBucketExpr[]
    }>
    projective: boolean
    separators: Array<{
      clique_a: number
      state_to_sep_id: number[]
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
  full_budget?: boolean
  remaining_share?: number
}

export type SolverPlan = {
  instant_unsat: boolean
  attempts: PlannedAttempt[]
  fallback_smtlib: string
  fallback_lift: ModelLift
}

const lit_num = (value: number): RealExpr => ({ tag: 'literal', value, ...(Number.isInteger(value) ? { source: value.toString() } : {}) })
const is_lit = (e: RealExpr, v: number): boolean => e.tag === 'literal' && e.value === v
const product = (factors: RealExpr[]): RealExpr => factors.length === 0 ? lit_num(1) : factors.reduce((left, right) => ({ tag: 'multiply', left, right }))
const times = (e: RealExpr, factors: RealExpr[]): RealExpr => factors.length === 0 ? e : product([e, ...factors])
const expr_key = (e: RealExpr): string => JSON.stringify(e)

const map_constraint = (c: Constraint, f: (e: RealExpr) => RealExpr, g: (c: Constraint) => Constraint = x => x): Constraint => {
  switch (c.tag) {
    case 'negation': return g({ ...c, constraint: map_constraint(c.constraint, f, g) })
    case 'conjunction': case 'disjunction': case 'conditional': case 'biconditional':
      return g({ ...c, left: map_constraint(c.left, f, g), right: map_constraint(c.right, f, g) })
    default: return g({ ...c, left: f(c.left), right: f(c.right) })
  }
}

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

type Fraction = { n: RealExpr, d: RealExpr[] }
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
      if (size === 0) return { n: lit_num(1), d: [] }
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
  const left = times(l.n, [...unsigned(dr), ...signed(dr), ...signed(dr), ...signed(dl), ...signed(shared)])
  const right = times(r.n, [...unsigned(dl), ...signed(dl), ...signed(dl), ...signed(dr), ...signed(shared)])
  return { ...node, left, right }
})

const sentence_letters = (s: Sentence, out = new Set<string>()): Set<string> => {
  switch (s.tag) {
    case 'value': return out
    case 'letter': out.add(letter_string(s)); return out
    case 'negation': case 'reliability': return sentence_letters(s.sentence, out)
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
    case 'ite': return {
      tag: 'ite',
      condition: map_constraint(e.condition, sub => simplify_real(sub, positive_vars)),
      then_expr: simplify_real(e.then_expr, positive_vars),
      else_expr: simplify_real(e.else_expr, positive_vars),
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

const LETK_DIGIT: Record<LETKTruthValue, number> = { T: 0, t: 1, b: 2, f: 3, F: 4, n: 5 }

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

const build_letk_reduced = (tt: TruthTable, constraints: Constraint[], regular: boolean): ReducedEncoding => {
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

  // Events per clique (we distinguish by designatedness) plus separator letters
  // (we distinguish by their full 6-valued assignment).
  const clique_events: Sentence[][] = tree.cliques.map(() => [])
  const clique_sep_letters: Letter[][] = tree.cliques.map(() => [])
  const add_event = (ci: number, s: Sentence) => clique_events[ci].push(s)
  for (const e of tree.edges) {
    for (const l of e.sep) {
      if (!clique_sep_letters[e.a].some(x => letter_string(x) === letter_string(l))) clique_sep_letters[e.a].push(l)
      if (!clique_sep_letters[e.b].some(x => letter_string(x) === letter_string(l))) clique_sep_letters[e.b].push(l)
    }
  }

  const collect_ev_real = (e: RealExpr) => {
    switch (e.tag) {
      case 'probability': add_event(find_clique(e.arg), e.arg); break
      case 'given_probability': {
        const conj: Sentence = { tag: 'conjunction', left: e.arg, right: e.given }
        const ci = find_clique(conj)
        add_event(ci, conj)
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

  type LETKCliqueInfo = {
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
  const clique_infos: LETKCliqueInfo[] = tree.cliques.map((letters, ci) => {
    const k = letters.length
    const n_states = Math.pow(6, k)
    const letter_idx = new Map<string, number>()
    letters.forEach((l, idx) => letter_idx.set(letter_string(l), idx))
    const powers = letters.map((_, idx) => Math.pow(6, k - 1 - idx))
    const evs = clique_events[ci]
    const seps = clique_sep_letters[ci]
    const sig_map = new Map<string, number>()
    const buckets: number[][] = []
    const local_state_to_bucket: number[] = new Array<number>(n_states)

    for (let s = 0; s < n_states; s++) {
      const get_val = (l: Letter): LETKTruthValue => {
        const idx = letter_idx.get(letter_string(l))!
        return LETK_VALUES[Math.floor(s / powers[idx]) % 6]!
      }
      const ev_sig = evs.map(ev => letk_designated(evaluate_letk_sentence(get_val, ev)) ? '1' : '0').join('')
      const sep_sig = seps.map(l => get_val(l)).join('')
      const sig = `${ev_sig}|${sep_sig}`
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
        local_s += LETK_DIGIT[table_letk_value(tt, letters[idx], oi)] * powers[idx]
      }
      orig_state_to_bucket[oi] = local_state_to_bucket[local_s]
    }

    const var_names = buckets.map((_, bi) => `@b_${ci}_${bi}`)
    return { letters, letter_idx, powers, n_states, buckets, local_state_to_bucket, orig_state_to_bucket, var_names }
  })

  const sentence_to_buckets = (ci: number, s: Sentence): number[] => {
    const info = clique_infos[ci]
    const hit = new Set<number>()
    for (let st = 0; st < info.n_states; st++) {
      const get_val = (l: Letter): LETKTruthValue => {
        const idx = info.letter_idx.get(letter_string(l))!
        return LETK_VALUES[Math.floor(st / info.powers[idx]) % 6]!
      }
      if (letk_designated(evaluate_letk_sentence(get_val, s))) hit.add(info.local_state_to_bucket[st])
    }
    return [...hit].sort((a, b) => a - b)
  }

  const sep_matching_buckets = (ci: number, sep: Letter[], sid: number): number[] => {
    const info = clique_infos[ci]
    const m = sep.length
    const sep_powers = sep.map((_, j) => Math.pow(6, m - 1 - j))
    const target_digits = sep.map((_, j) => Math.floor(sid / sep_powers[j]) % 6)
    const sep_clique_idxs = sep.map(l => info.letter_idx.get(letter_string(l))!)
    const hit = new Set<number>()
    for (let st = 0; st < info.n_states; st++) {
      let ok = true
      for (let j = 0; j < m; j++) {
        const idx = sep_clique_idxs[j]
        if (Math.floor(st / info.powers[idx]) % 6 !== target_digits[j]) { ok = false; break }
      }
      if (ok) hit.add(info.local_state_to_bucket[st])
    }
    return [...hit].sort((a, b) => a - b)
  }

  // Zero/positive propagation from top-level asserted conjunctions using exact
  // LET_K+ designatedness (never assuming ~phi is the complement of phi).
  const zero_buckets = new Set<string>()
  const positive_buckets = new Set<string>()
  const all_bucket_vars: string[] = []
  clique_infos.forEach(info => info.var_names.forEach(v => all_bucket_vars.push(v)))
  if (regular) all_bucket_vars.forEach(v => positive_buckets.add(v))

  const top_level = constraints.flatMap(extract_top_level)

  const mark_zero_one = (e: RealExpr, val: 0 | 1) => {
    if (e.tag === 'probability') {
      const ci = find_clique(e.arg)
      const bs = sentence_to_buckets(ci, e.arg)
      if (val === 0) {
        bs.forEach(bi => zero_buckets.add(clique_infos[ci].var_names[bi]))
      } else {
        const hit = new Set(bs)
        clique_infos[ci].var_names.forEach((v, bi) => { if (!hit.has(bi)) zero_buckets.add(v) })
      }
    } else if (e.tag === 'given_probability') {
      const conj: Sentence = { tag: 'conjunction', left: e.arg, right: e.given }
      const ci = find_clique(conj)
      const conj_bs = sentence_to_buckets(ci, conj)
      const given_bs = sentence_to_buckets(ci, e.given)
      const conj_set = new Set(conj_bs)
      if (val === 0) {
        conj_bs.forEach(bi => zero_buckets.add(clique_infos[ci].var_names[bi]))
        const rem = given_bs.filter(bi => !conj_set.has(bi))
        if (rem.length === 1) positive_buckets.add(clique_infos[ci].var_names[rem[0]])
      } else {
        // Pr(arg | given) = 1 => every state where given is designated and arg&given is NOT designated has mass 0.
        given_bs.forEach(bi => {
          if (!conj_set.has(bi)) zero_buckets.add(clique_infos[ci].var_names[bi])
        })
        if (conj_bs.length === 1) positive_buckets.add(clique_infos[ci].var_names[conj_bs[0]])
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

  let changed = true
  while (changed) {
    changed = false
    for (const e of tree.edges) {
      const n_sep = Math.pow(6, e.sep.length)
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
        const conj: Sentence = { tag: 'conjunction', left: e.arg, right: e.given }
        const ci = find_clique(conj)
        const num_vars = sentence_to_buckets(ci, conj).map(bi => clique_infos[ci].var_names[bi])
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

  // Exact unused-bucket zeroing for non-regular strictly homogeneous single-clique problems.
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
      const pre_h = constraints
        .map(c => map_constraint(c, e => trans_real(e, false)))
        .map(c => guard_div0_conditions_in_constraint(c))
        .map(c => map_constraint(c, e => simplify_real(e, positive_buckets)))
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

  // Translate FIRST (turning Pr(A|B) into divide(Pr(A&B), Pr(B))), THEN guard denominators.
  const translated_cs = constraints
    .map(c => map_constraint(c, e => trans_real(e, true)))
    .map(c => guard_div0_conditions_in_constraint(c))
    .map(c => map_constraint(c, e => simplify_real(e, positive_buckets)))
  const cleared_cs = translated_cs.map(c => map_constraint(clear_fractions(c, is_state_var), e => simplify_real(e, positive_buckets)))

  const sep_eqs: Constraint[] = []
  const lift_separators: Array<{ clique_a: number, state_to_sep_id: number[], sep_buckets: number[][] }> = []
  for (const e of tree.edges) {
    const m = e.sep.length
    const n_sep = Math.pow(6, m)
    const sep_powers = e.sep.map((_, j) => Math.pow(6, m - 1 - j))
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
        sid += LETK_DIGIT[table_letk_value(tt, e.sep[j], oi)] * sep_powers[j]
      }
      state_to_sep_id[oi] = sid
    }
    lift_separators.push({ clique_a: e.a, state_to_sep_id, sep_buckets })
  }

  const emit_c = (c: Constraint): string => s_to_string(constraint_to_smtlib(c), false).split(real_variable_id('@')).join('')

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

  let smt_proj: string | undefined
  let lift_proj: ModelLift | undefined
  if (clique_infos.length === 1 && active_vars.length > 1) {
    const pos_live = active_vars.find(v => positive_buckets.has(v))
    if (pos_live !== undefined) {
      const h_cs = constraints
        .map(c => map_constraint(c, e => trans_real(e, false)))
        .map(c => guard_div0_conditions_in_constraint(c))
        .map(c => map_constraint(c, e => simplify_real(e, positive_buckets)))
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
              const conj: Sentence = { tag: 'conjunction', left: e.arg, right: e.given }
              const ci = find_clique(conj)
              const num_vars = sentence_to_buckets(ci, conj).map(bi => clique_infos[ci].var_names[bi])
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
        const gp_cs = constraints
          .map(c => map_constraint(c, trans_gen_proj))
          .map(c => guard_div0_conditions_in_constraint(c))
          .map(c => map_constraint(c, e => simplify_real(e, positive_buckets)))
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

const build_letk_states_smt = (tt: TruthTable, constraints: Constraint[], regular: boolean): string => {
  const translated = translate_constraints_letk(tt, constraints)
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

export const build_letk_solver_plan = (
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
    red = build_letk_reduced(tt, constraints, regular)
  } catch (error) {
    console.error('Unable to build reduced LET_K+ solver input', error)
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
  const letk_sum_sign_groups: string[][] = []
  for (const branch_constraints of build_sum_sign_branch_sets(constraints)) {
    const branch_smts: string[] = []
    let all_instant_unsat = true
    for (const bc of branch_constraints) {
      let red_b: ReducedEncoding | undefined
      try {
        red_b = build_letk_reduced(tt, bc, regular)
      } catch {
        red_b = undefined
      }
      if (red_b?.instant_unsat) continue
      all_instant_unsat = false
      branch_smts.push(red_b?.smt_proj ?? red_b?.smt_cleared ?? build_letk_states_smt(tt, bc, regular))
    }
    if (all_instant_unsat) {
      return { instant_unsat: true, attempts: [], fallback_smtlib: states_smtlib, fallback_lift: { kind: 'direct' } }
    }
    letk_sum_sign_groups.push(branch_smts)
    attempts.push({
      smtlib: branch_smts[0],
      unsat_branches: branch_smts,
      strategy: { tactic: 'pre-nlsat', params: { variable_ordering_strategy: 1 } },
      ms: 300,
      accept: 'unsat-only',
    })
  }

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

  // Deeper sum-sign case split, bounded by a share of remaining time.
  for (const branch_smts of letk_sum_sign_groups) {
    attempts.push({
      smtlib: branch_smts[0],
      unsat_branches: branch_smts,
      strategy: { tactic: 'pre-nlsat', params: { variable_ordering_strategy: 1 } },
      ms: 9000,
      remaining_share: 0.25,
      accept: 'unsat-only',
    })
  }

  // Sound one-sided monotonicity shortcuts.
  if (regular) {
    let nr_smt: string | undefined
    let nr_lift: ModelLift = { kind: 'direct' }
    if (structural_shrink) {
      try {
        const nr = build_letk_reduced(tt, constraints, false)
        nr_smt = nr.smt_cleared
        nr_lift = nr.lift_standard
      } catch {
        nr_smt = undefined
      }
    }
    if (nr_smt === undefined) nr_smt = build_letk_states_smt(tt, constraints, false)
    attempts.push({ smtlib: nr_smt, strategy: { tactic: 'qfnra-nlsat', params: { variable_ordering_strategy: 1 } }, ms: 200, accept: 'unsat-only', lift: nr_lift })
  } else if (red !== undefined) {
    try {
      const reg_red = build_letk_reduced(tt, constraints, true)
      if (!reg_red.instant_unsat) {
        attempts.push({ smtlib: reg_red.smt_cleared, strategy: { tactic: 'pre-nlsat', params: { variable_ordering_strategy: 2 } }, ms: 250, accept: 'sat-only', lift: reg_red.lift_standard })
      }
    } catch {
      // ignore
    }
  }

  if (red !== undefined && (structural_shrink || shrank)) {
    attempts.push({ smtlib: red.smt_cleared, strategy: { tactic: 'qfnra-nlsat', params: { variable_ordering_strategy: 1 } }, ms: 1500, lift: red.lift_standard })
    attempts.push({ smtlib: red.smt_cleared, strategy: { tactic: 'default' }, ms: 2000, lift: red.lift_standard })
  } else {
    attempts.push({ smtlib: states_smtlib, strategy: { tactic: 'qfnra-nlsat', params: { variable_ordering_strategy: 1 } }, ms: 1500 })
  }

  const use_reduced = red !== undefined && (structural_shrink || shrank)
  return {
    instant_unsat: false,
    attempts,
    fallback_smtlib: use_reduced ? red!.smt_cleared : states_smtlib,
    fallback_lift: use_reduced ? red!.lift_standard : { kind: 'direct' },
  }
}

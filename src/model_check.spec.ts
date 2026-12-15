import { beforeAll, expect, test } from 'vitest'
import { assert_parse_constraint } from './parser'
import { TruthTable, variables_in_constraints } from './pr_sat'
import { Random } from './random'
import type { PrSat } from './types'
import { init_z3, pr_sat, pr_sat_wrapped, WrappedSolver, type ModelAssignmentOutput } from './z3_integration'
import { build_solver_plan } from './solver_inputs'

// Check the actual table, including the eliminated row, independently of
// translation, model lifting, and Evaluate. All witnesses in these tests
// lie in Q(sqrt(2)). Unsupported expressions or roots must fail the test.
class Exact {
  // (a + b sqrt(2)) / d
  constructor(readonly a: bigint, readonly b = 0n, readonly d = 1n) {
    if (d <= 0n) throw new Error('invalid denominator')
  }
  add(y: Exact) { return new Exact(this.a*y.d + y.a*this.d, this.b*y.d + y.b*this.d, this.d*y.d) }
  neg() { return new Exact(-this.a, -this.b, this.d) }
  mul(y: Exact) { return new Exact(this.a*y.a + 2n*this.b*y.b, this.a*y.b + this.b*y.a, this.d*y.d) }
  div(y: Exact) {
    const norm = y.a*y.a - 2n*y.b*y.b
    const m = norm < 0n ? -y.d : y.d
    return this.mul(new Exact(m*y.a, -m*y.b, norm < 0n ? -norm : norm))
  }
  sign() {
    if (this.a === 0n && this.b === 0n) return 0
    const dominant = this.a*this.a > 2n*this.b*this.b ? this.a : this.b
    return dominant > 0n ? 1 : -1
  }
}

const zero = new Exact(0n)
const one = new Exact(1n)
const decimal = (s: string) => new Exact(BigInt(s.replace('.', '')), 0n, 10n ** BigInt(s.split('.')[1]?.length ?? 0))
const read = (v: ModelAssignmentOutput): Exact => {
  if (v.tag === 'literal') return decimal(v.source ?? String(v.value))
  if (v.tag === 'negative') return read(v.inner).neg()
  if (v.tag === 'rational') return read(v.numerator).div(read(v.denominator))
  if (v.tag === 'generic-root-obj' && v.degree === 2) {
    const [a,b,c] = (v.coefficient_sources ?? v.coefficients).map(BigInt)
    const delta = b*b - 4n*a*c
    // Integer bisection for the coefficient of sqrt(2) in sqrt(delta).
    let lo = 0n, hi = delta + 1n
    while (hi - lo > 1n) {
      const mid = (lo + hi) / 2n
      if (2n*mid*mid <= delta) lo = mid
      else hi = mid
    }
    expect(2n*lo*lo).toBe(delta)
    expect([1, 2]).toContain(v.index)
    return new Exact(a > 0n ? -b : b, v.index === 1 ? -lo : lo, 2n*(a > 0n ? a : -a))
  }
  throw new Error(JSON.stringify(v))
}

function checkTable(tt: TruthTable, cells: Record<number, ModelAssignmentOutput>, constraints: PrSat['Constraint'][], regular: boolean) {
  expect(Object.keys(cells)).toHaveLength(tt.n_states())
  const states = Array.from(tt.state_indices(), i => read(cells[i]))
  for (const state of states) expect(state.sign()).toBeGreaterThanOrEqual(regular ? 1 : 0)
  expect(states.reduce((s, x) => s.add(x), zero).add(one.neg()).sign()).toBe(0)
  const holds = (s: PrSat['Sentence'], i: number): boolean => {
    switch (s.tag) {
      case 'letter': return tt.letter_value_from_index(s, i)
      case 'negation': return !holds(s.sentence, i)
      case 'conjunction': return holds(s.left, i) && holds(s.right, i)
      default: throw new Error(s.tag)
    }
  }
  const mass = (s: PrSat['Sentence']) => states.reduce((n, x, i) => holds(s, i) ? n.add(x) : n, zero)
  const value = (e: PrSat['RealExpr']): Exact => {
    switch (e.tag) {
      case 'literal': return decimal(e.source ?? String(e.value))
      case 'probability': return mass(e.arg)
      case 'given_probability': return mass({ tag: 'conjunction', left: e.arg, right: e.given }).div(mass(e.given))
      case 'plus': return value(e.left).add(value(e.right))
      case 'minus': return value(e.left).add(value(e.right).neg())
      case 'negative': return value(e.expr).neg()
      case 'multiply': return value(e.left).mul(value(e.right))
      case 'divide': return value(e.numerator).div(value(e.denominator))
      case 'power':
        expect(value(e.exponent)).toEqual(new Exact(2n))
        return value(e.base).mul(value(e.base))
      default: throw new Error(e.tag)
    }
  }
  for (const c of constraints) {
    if (c.tag === 'negation' || c.tag === 'conditional' || c.tag === 'biconditional' ||
        c.tag === 'disjunction' || c.tag === 'conjunction') throw new Error(c.tag)
    const sign = value(c.left).add(value(c.right).neg()).sign()
    const valid = { equal: sign === 0, not_equal: sign !== 0, greater_than: sign > 0, less_than: sign < 0,
      greater_than_or_equal: sign >= 0, less_than_or_equal: sign <= 0 }
    expect(valid[c.tag]).toBe(true)
  }
}

let engine: Awaited<ReturnType<typeof init_z3>>
let solver: WrappedSolver
beforeAll(async () => {
  engine = await init_z3()
  solver = new WrappedSolver(engine, init_z3)
})

type Case = { id: string, lines: string[], regular: boolean, expect: 'sat' | 'unsat' }
const cases: Case[] = [
  { id: 'K1 given=1 nonreg', lines: ['Pr(A | B) = 1', 'Pr(B) = 1/2'], regular: false, expect: 'sat' },
  { id: 'K1b given=1 nonreg nonlinear', lines: ['Pr(A | B) = 1', 'Pr(B)^2 = 1/4', 'Pr(A) < 3/4'], regular: false, expect: 'sat' },
  { id: 'K2 partial zero across separator', lines: ['Pr(A & B) = 0', 'Pr(B) = 1/2', 'Pr(C | B) = 1/2'], regular: false, expect: 'sat' },
  { id: 'K3 Pr<=1', lines: ['Pr(A) <= 1', 'Pr(A) = 1/2'], regular: false, expect: 'sat' },
  { id: 'K4 d/d with d possibly 0', lines: ['Pr(A | B) / Pr(A | B) = 1', 'Pr(A & B) = 0'], regular: false, expect: 'unsat' },
  { id: 'K6 homogeneous, no given, mass on unused bucket', lines: ['Pr(A) = 2 * Pr(A)'], regular: false, expect: 'sat' },
  { id: 'K6b same, two used buckets', lines: ['Pr(A & B) = 2 * Pr(A & B)', 'Pr(A & ~B) = 3 * Pr(A & ~B)'], regular: false, expect: 'sat' },
  { id: 'K7a signed denominator', lines: ['1 / (Pr(A) - Pr(B)) < -1'], regular: false, expect: 'sat' },
  { id: 'K7b signed denominator unsat', lines: ['Pr(A | B) / (Pr(A) - Pr(B)) > 1', 'Pr(A) < Pr(B)'], regular: false, expect: 'unsat' },
  { id: 'K8 sum-sign with minus (nonreg)', lines: ['Pr(A | B) - Pr(A | C) < -1/2'], regular: false, expect: 'sat' },
  { id: 'K8 sum-sign with minus (regular)', lines: ['Pr(A | B) - Pr(A | C) < -1/2'], regular: true, expect: 'sat' },
  { id: 'K10 sum-sign with constant summand', lines: ['Pr(A | B) + Pr(A | C) + 1 > 5/2'], regular: true, expect: 'sat' },
  { id: 'K12 Pr(E)>0 with E over two buckets', lines: ['Pr(A) > 0', 'Pr(A & B) = 0'], regular: false, expect: 'sat' },
  { id: 'K13 undefined given at top level', lines: ['Pr(A | B) = 0', 'Pr(B) = 0'], regular: false, expect: 'unsat' },
  { id: 'K14 running intersection (B in two cliques)', lines: ['Pr(A & B & C) = 1/2', 'Pr(D & ~B & C) = 2/3', 'Pr(E & C) = 1/5'], regular: false, expect: 'unsat' },
  { id: 'K15 four-cycle needs a fill edge', lines: ['Pr(B & C) = 3/5', 'Pr(D & ~C) = 3/5', 'Pr(A & B) > 0', 'Pr(D & A) > 0'], regular: false, expect: 'unsat' },
  { id: 'K16 irrational, size-2 buckets, separator (nonreg)', lines: ['Pr(A)^2 = 1/2', 'Pr(~A & B) > 1/10', 'Pr(~A & C) > 1/10'], regular: false, expect: 'sat' },
  { id: 'K16 irrational, size-2 buckets, separator (regular)', lines: ['Pr(A)^2 = 1/2', 'Pr(~A & B) > 1/10', 'Pr(~A & C) > 1/10'], regular: true, expect: 'sat' },
]
for (const c of cases) {
  test(c.id, async () => {
    const constraints = c.lines.map(line => assert_parse_constraint(line))
    const tt = new TruthTable(variables_in_constraints(constraints))
    const { solver_output: out } = await pr_sat_wrapped(solver, tt, constraints, { regular: c.regular })
    expect(out.status).toBe(c.expect)
    if (out.status === 'sat') checkTable(tt, out.state_assignments, constraints, c.regular)
  })
}

test('check a projective lift independently of the solver evaluator', async () => {
  const constraints = ['Pr(A | B) > Pr(A)', 'Pr(C | B) > Pr(C)'].map(line => assert_parse_constraint(line))
  const tt = new TruthTable(variables_in_constraints(constraints))
  const attempt = build_solver_plan(tt, constraints, true, '').attempts.find(a => a.smtlib.includes('(declare-const u_1 Real)'))
  if (!attempt) throw new Error('missing generalized projective input')
  expect(attempt.lift).toMatchObject({ kind: 'reduced', projective: true })
  const result = await solver.solve(attempt.smtlib, 10_000, undefined, undefined, [], attempt.lift)
  if (result.status !== 'sat') throw new Error(result.status)
  checkTable(tt, result.state_assignments, constraints, true)
})

const seed = 'conditional-chain-20261215'
const rng = new Random(seed)
for (let i = 0; i < 32; ++i) {
  const fraction = () => rng.integer({ lower: 0, upper: 5 }) + '/5'
  const regular = rng.boolean()
  const lines = ['Pr(A | B) = ' + fraction(), 'Pr(B | C) = ' + fraction(), 'Pr(C) = ' + fraction(),
    'Pr(A & C) ' + (rng.boolean() ? '< ' : '>= ') + fraction()]
  test(`${seed} #${i}, Regular ${regular}: ${lines.join(', ')}`, async () => {
    const constraints = lines.map(line => assert_parse_constraint(line))
    const tt = new TruthTable(variables_in_constraints(constraints))
    const classic = await pr_sat(engine.Context('reference'), constraints, regular)
    expect(['sat', 'unsat']).toContain(classic.status)
    const { solver_output: out } = await pr_sat_wrapped(solver, tt, constraints, { regular })
    expect(out.status).toBe(classic.status)
    if (out.status === 'sat') checkTable(tt, out.state_assignments, constraints, regular)
  })
}

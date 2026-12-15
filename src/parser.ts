import P from 'parsimmon'
import { BINARY_LEFT, BINARY_RIGHT, make_parser, operators, PREFIX } from "./parsimmon_expr"
import { clause, default_clause, match_s, S, spv } from "./s"
import { sentence_builder, real_expr_builder, constraint_builder, possible_constraint_connectives, possible_sentence_connectives, exponent_problem, ExponentProblem, MAX_ABS_SOLVER_EXPONENT, MAX_POWER_EXPANSION } from './pr_sat'
import { assert_exists, assert_result, Res } from './utils'
import { ConstraintOrRealExpr, PrSat, RealExprMap } from './types'

type Sentence = PrSat['Sentence']
type RealExpr = PrSat['RealExpr']
type Constraint = PrSat['Constraint']

const { val, letter, not, and, or, imp, iff } = sentence_builder
const { lit, neg, power, multiply, divide, plus, minus, pr, cpr, vbl } = real_expr_builder
const { eq, neq, lt, lte, gt, gte, cnot, cand, cor, cimp, ciff } = constraint_builder

class InvalidExponentError extends Error {}

// Reasons the parser states in words. Parsimmon lists them among the tokens it
// would also have accepted at that point; the reason is clearer on its own.
const plain_reasons = new Set<string>()
const plain_reason = (message: string): string => {
  plain_reasons.add(message)
  return message
}

const exponent_problem_message = (problem: ExponentProblem): string => {
  if (problem.tag === 'not_integer_literal') {
    return 'exponent must be an integer literal'
  } else if (problem.tag === 'too_large') {
    return `exponent must be between -${MAX_ABS_SOLVER_EXPONENT} and ${MAX_ABS_SOLVER_EXPONENT}`
  } else if (problem.nested) {
    return `nested exponents multiply to more than ${MAX_POWER_EXPANSION} terms`
  } else {
    return `power expands to more than ${MAX_POWER_EXPANSION} terms`
  }
}

const finish_real_expr_parse = (s: S): RealExpr => {
  const a = spv('a')
  const b = spv('b')
  return match_s(s, [
    // This is rough because the types of a and b aren't actually S!
    clause<{ a: 'number' }, RealExpr>({ a: 'number' },
      a,
      (m) => lit(m('a'))),
    clause<{ a: 's' }, RealExpr>({ a: 's' },
      ['Negate', a],
      (m) => neg(finish_real_expr_parse(m('a')))),
    clause<{ a: 's', b: 's' }, RealExpr>({ a: 's', b: 's' },
      ['Exponentiate', a, b],
      (m) => {
        const exp = finish_real_expr_parse(m('b'))
        const base = finish_real_expr_parse(m('a'))
        // The solver expands powers into products, so only integer literal
        // exponents within the documented limits are meaningful. Reject the
        // rest here, not at solve time.
        const problem = exponent_problem(base, exp)
        if (problem !== undefined) {
          throw new InvalidExponentError(exponent_problem_message(problem))
        }
        return power(base, exp)
      }) ,
    clause<{ a: 's', b: 's' }, RealExpr>({ a: 's', b: 's' },
      ['Multiply', a, b],
      (m) => multiply(finish_real_expr_parse(m('a')), finish_real_expr_parse(m('b')))),
    clause<{ a: 's', b: 's' }, RealExpr>({ a: 's', b: 's' },
      ['Divide', a, b],
      (m) => divide(finish_real_expr_parse(m('a')), finish_real_expr_parse(m('b')))),
    clause<{ a: 's', b: 's' }, RealExpr>({ a: 's', b: 's' },
      ['Add', a, b],
      (m) => plus(finish_real_expr_parse(m('a')), finish_real_expr_parse(m('b')))),
    clause<{ a: 's', b: 's' }, RealExpr>({ a: 's', b: 's' },
      ['Subtract', a, b],
      (m) => minus(finish_real_expr_parse(m('a')), finish_real_expr_parse(m('b')))),
    default_clause((s) => s('s') as any as RealExpr)
  ])
}

const ctag_to_c_parser = (ctag: Constraint['tag']): P.Parser<any> => {
  const connectives = [...possible_constraint_connectives[ctag]].sort((a, b) => b.length - a.length)
  if (connectives.length === 1) {
    return P.string(connectives[0]).trim(P.optWhitespace)
  } else {
    return P.alt(...connectives.map((c) => P.string(c))).trim(P.optWhitespace)
  }
}

const stag_to_c_parser = (stag: Sentence['tag']): P.Parser<any> => {
  const connectives = [...possible_sentence_connectives[stag]].sort((a, b) => b.length - a.length)
  if (connectives.length === 1) {
    return P.string(connectives[0]).trim(P.optWhitespace)
  } else {
    return P.alt(...connectives.map((c) => P.string(c))).trim(P.optWhitespace)
  }
}

const comparisons: [Constraint['tag'], (left: RealExpr, right: RealExpr) => Constraint][] = [
  ['equal', eq],
  ['not_equal', neq],
  ['less_than', lt],
  ['greater_than', gt],
  ['less_than_or_equal', lte],
  ['greater_than_or_equal', gte],
]

const right_assoc_binary = <T>(factor: P.Parser<T>, op: P.Parser<(left: T, right: T) => T>): P.Parser<T> => {
  let parser: P.Parser<T>
  parser = P.lazy(() =>
    P.seqMap(
      factor,
      P.seq(op, parser).fallback(undefined),
      (left, rest) => rest === undefined ? left : rest[0](left, rest[1]),
    )
  )
  return parser
}

const normalize_numeric_literal_source = (source: string): string => {
  const [integer, decimal] = source.split('.')
  const normalized_integer = (integer ?? '0').replace(/^0+(?=\d)/, '') || '0'
  return decimal === undefined ? normalized_integer : `${normalized_integer}.${decimal}`
}

const parse_numeric_literal = (source: string): RealExprMap['literal'] => {
  const normalized = normalize_numeric_literal_source(source)
  const value = parseFloat(normalized)
  const should_keep_source =
    !Number.isFinite(value) ||
    value.toString() !== normalized ||
    (Number.isInteger(value) && !Number.isSafeInteger(value))
  return lit(value, should_keep_source ? normalized : undefined)
}

const ConstraintLang = P.createLanguage({
  // Logical precedence, from tightest to loosest:
  // negation, conjunction, disjunction, conditional, biconditional.
  // Implication remains right-associative, as do the associative operators.
  // Trimmed so that a space before or after a line never matters. Arithmetic
  // is trimmed already; '(' and ')' around a constraint are not.
  Constraint: (r) => r.CIff.trim(P.optWhitespace),
  CIff: (r) => right_assoc_binary(r.CImp, ctag_to_c_parser('biconditional').result(ciff)),
  CImp: (r) => right_assoc_binary(r.COr, ctag_to_c_parser('conditional').result(cimp)),
  COr: (r) => right_assoc_binary(r.CAnd, ctag_to_c_parser('disjunction').result(cor)),
  CAnd: (r) => right_assoc_binary(r.ConstraintFactor, ctag_to_c_parser('conjunction').result(cand)),
  ConstraintFactor: (r) => P.alt(
    r.Comparison,
    r.CNot,
    P.string('(').then(P.optWhitespace).then(r.Constraint).skip(P.optWhitespace).skip(P.string(')')),
  ),
  // The left-hand expression is parsed once, and the comparison symbols are
  // then tried in the order of `comparisons`. Parsing it again for each symbol
  // made every level of parentheses six times as expensive.
  Comparison: (r) => P.seqMap(
    r.RealExpr.skip(P.optWhitespace),
    P.alt(...comparisons.map(([ctag, build]) =>
      P.seq(ctag_to_c_parser(ctag).skip(P.optWhitespace).result(build), r.RealExpr))),
    (left, [build, right]) => build(left, right)),
  CNot: (r) => ctag_to_c_parser('negation').skip(P.optWhitespace).then(r.ConstraintFactor)
    .map((inner) => cnot(inner)),
  
  ProbabilityLead: () => P.alt(P.string('Pr('), P.string('P('), P.string('p(')),

  RealExprBase: (r) => P.alt(
    P.string('(').then(P.optWhitespace).then(r.RealExpr).skip(P.optWhitespace).skip(P.string(')')),
    P.seq(r.ProbabilityLead, P.optWhitespace, r.Sentence, P.optWhitespace, P.string('|'), P.optWhitespace, r.Sentence, P.optWhitespace, P.string(')'))
      .map(([_lp, _lw, s, _mlw, _sep, _mrw, r]) => cpr(s, r)),
    r.ProbabilityLead.then(P.optWhitespace).then(r.Sentence).skip(P.optWhitespace).skip(P.string(')'))
      .map((s) => pr(s)),
    P.regexp(/[0-9]+(\.[0-9]+)?/).map(parse_numeric_literal),
    // Real variables are lower-case words. An upper-case letter here is almost
    // always a sentence letter missing its `Pr(...)`, so it is a syntax error.
    P.regexp(/[a-z]+/).map((n) => vbl(n)),
    // P.regexp(/[0-9]+/).map((n) => parseInt(n)),
  ),
  PreRealExpr: (r) => make_parser(
    r.RealExprBase,
    [
      { type: BINARY_RIGHT, ops: operators({ Exponentiate: '^' }) },
      { type: PREFIX, ops: operators({ Negate: '-' }) },
      { type: BINARY_LEFT, ops: operators({ Multiply: '*', Divide: '/' }) },
      { type: BINARY_LEFT, ops: operators({ Add: '+', Subtract: '-' }) },
    ]),
  RealExpr: (r) => r.PreRealExpr.chain((s) => {
    try {
      return P.of(finish_real_expr_parse(s))
    } catch (e) {
      if (e instanceof InvalidExponentError) {
        return P.fail(plain_reason(e.message))
      }
      throw e
    }
  }),

  Sentence: (r) => r.SIff,
  SIff: (r) => right_assoc_binary(r.SImp, stag_to_c_parser('biconditional').result(iff)),
  SImp: (r) => right_assoc_binary(r.SOr, stag_to_c_parser('conditional').result(imp)),
  SOr: (r) => right_assoc_binary(r.SAnd, stag_to_c_parser('disjunction').result(or)),
  SAnd: (r) => right_assoc_binary(r.SentenceFactor, stag_to_c_parser('conjunction').result(and)),
  SentenceFactor: (r) => P.alt(
    r.Not,
    r.WrappedSentence,
    P.string('true').or(P.string('⊤')).map(() => val(true)),
    P.string('false').or(P.string('⊥')).map(() => val(false)),
    r.SL
  ),
  WrappedSentence: (r) => P.seq(P.string('('), P.optWhitespace, r.Sentence, P.optWhitespace, P.string(')'))
    .map(([_l, _lp, s, _rp, _r]) => s),
  SL: () => P.seq(P.regexp(/[A-Z]/), P.regexp(/([1-9][0-9]*)?/)).chain(([id, digits]) => {
    const index = digits.length > 0 ? parseInt(digits) : 0
    // Letters are told apart by this number, so it has to be exact: from 2^53
    // on, differently typed subscripts would become the same letter.
    return Number.isSafeInteger(index) ? P.of(letter(id, index)) : P.fail(plain_reason('sentence-letter subscript must be below 2^53'))
  }),
  Not: (r) => P.seq(stag_to_c_parser('negation'), P.optWhitespace, r.SentenceFactor).map(([_1, _2, s]) => not(s)),
})

const parse_error_to_string = (error: P.Failure): string => {
  const reasons = error.expected.filter((e) => plain_reasons.has(e))
  if (reasons.length > 0) {
    return `At column ${error.index.column}\n${reasons.join('; ')}`
  }
  return `At column ${error.index.column}\nexpected ${error.expected.join(' ')}`
}

const TOO_DEEP_MESSAGE = 'Input is too long or too deeply nested to parse.'

// A chain such as `1 + 1 + ... + 1` costs the parser no recursion, so the
// call-stack guard below does not see it, but it parses to a tree as deep as
// the chain is long. The row preview nests one element per level, and the
// browser's layout of that freezes the page from a few hundred levels on.
// This is the most operands one chain of + - * / may have, and more generally
// the deepest that arithmetic may nest.
export const MAX_REAL_EXPR_DEPTH = 256

const real_expr_tags: ReadonlySet<string> = new Set<RealExpr['tag']>([
  'literal', 'variable', 'state_variable_sum', 'probability', 'given_probability',
  'negative', 'power', 'plus', 'minus', 'multiply', 'divide',
])

// Not recursive: the trees it has to refuse can be thousands of levels deep.
const has_too_deep_real_expr = (root: Sentence | RealExpr | Constraint | ConstraintOrRealExpr): boolean => {
  // Each entry is a node and the depth of arithmetic nesting it sits at.
  const pending: [unknown, number][] = [[root, 0]]
  while (pending.length > 0) {
    const [node, depth_above] = assert_exists(pending.pop())
    if (typeof node !== 'object' || node === null || !('tag' in node)) {
      continue
    }
    const depth = real_expr_tags.has(node.tag as string) ? depth_above + 1 : 0
    if (depth > MAX_REAL_EXPR_DEPTH) {
      return true
    }
    for (const child of Object.values(node)) {
      pending.push([child, depth])
    }
  }
  return false
}

// The parser is recursive, so an extremely long or deeply nested line can
// exhaust the call stack. Report that as an ordinary parse error.
const parse_guarding_stack = <T>(parser: P.Parser<T>, input: string): P.Result<T> | undefined => {
  try {
    return parser.parse(input)
  } catch (e) {
    if (e instanceof RangeError) {
      return undefined
    }
    throw e
  }
}

const parser_to_parse_func = <T extends Sentence | RealExpr | Constraint | ConstraintOrRealExpr>(parser: P.Parser<T>) => (input: string): Res<T, string> => {
  const parsed = parse_guarding_stack(parser, input)
  if (parsed === undefined) {
    return [false, TOO_DEEP_MESSAGE]
  }
  if (!parsed.status) {
    return [false, parse_error_to_string(parsed)]
  } else if (has_too_deep_real_expr(parsed.value)) {
    return [false, TOO_DEEP_MESSAGE]
  } else {
    return [true, parsed.value]
  }
}

const parse_func_to_asserted_func = <T>(parse: (input: string) => Res<T, string>) => (input: string): T => {
  return assert_result(parse(input))
}

export const parse_sentence = parser_to_parse_func<Sentence>(ConstraintLang.Sentence)
export const parse_real_expr = parser_to_parse_func<RealExpr>(ConstraintLang.RealExpr)
export const parse_constraint = parser_to_parse_func<Constraint>(ConstraintLang.Constraint)

export const assert_parse_sentence = parse_func_to_asserted_func(parse_sentence)
export const assert_parse_real_expr = parse_func_to_asserted_func(parse_real_expr)
export const assert_parse_constraint = parse_func_to_asserted_func(parse_constraint)

const ConstraintOrRealExprParser: P.Parser<ConstraintOrRealExpr> = P.alt(
  ConstraintLang.Constraint.map((e): ConstraintOrRealExpr => ({ tag: 'constraint', constraint: e })),
  ConstraintLang.RealExpr.map((e): ConstraintOrRealExpr => ({ tag: 'real_expr', real_expr: e })),
)

export const parse_constraint_or_real_expr = parser_to_parse_func<ConstraintOrRealExpr>(ConstraintOrRealExprParser)

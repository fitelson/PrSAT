import { Editable, rEditable } from './editable';
import { el, math_el, tel } from "./el";
import { assert, assert_exists, fallthrough } from "./utils";
import { parse_constraint, parse_constraint_or_real_expr } from "./parser";
import { constraint_to_string, letter_string, TruthTable, variables_in_constraints } from "./pr_sat";
import { exact_coefficients, FancyEvaluatorOutput, init_z3, literal_text, unevaluated_value_text, ModelAssignmentOutput, pr_sat_wrapped, PrSATResult, SOLVER_FAILED_PREFIX, WrappedSolver, WrappedSolverResult } from "./z3_integration";
import { ConstraintOrRealExpr, PrSat } from "./types";
import { InputBlockLogic } from "./display_logic";
import { constraint_to_html, real_expr_to_html, state_id } from "./prsat_to_html";
import { generic_input_block, split_input, SplitInput } from "./block_playground";

import * as TestId from '../tests/test_ids'
import * as Constants from './constants'

import './style.css'
import { download } from './download';
import * as htmlToImage from 'html-to-image';

const root = assert_exists(document.getElementById('app'), 'Root element with id \'#app\' doesn\'t exist!')

type Constraint = PrSat['Constraint']

// https://stackoverflow.com/questions/4827044/how-to-detect-mathml-tag-support-mfrac-mtable-from-javascript
const hasMathMLSupport = () => {
  const div = document.createElement("div");
  div.innerHTML = '<math><mfrac><mn>1</mn><mn>2</mn></mfrac></math>' +
                  '<math><mn>1</mn></math>';
  document.body.appendChild(div);
  const has_mathml = assert_exists(div.firstElementChild?.firstElementChild).getBoundingClientRect().height > assert_exists(div.lastElementChild?.firstElementChild).getBoundingClientRect().height + 1;
  div.remove()
  return has_mathml
}

const display_polynomial_coefficient = (c: bigint): Node => {
  if (c < 0n) {
    return math_el('mrow', {}, math_el('mo', {}, '-'), math_el('mi', {}, (-c).toString()))
  } else {
    return math_el('mi', {}, c.toString())
  }
}

const display_polynomial_term = (c: bigint, degree: number): Node => {
  assert(c !== 0n, 'coefficient === zero so it shouldn\'t be displayed!')
  const dc = display_polynomial_coefficient
  if (degree === 0) {
    return dc(c)
  } else if (degree === 1) {
    const x = math_el('mi', {}, 'x')
    if (c === 1n) {
      return x
    } else if (c === -1n) {
      return math_el('mrow', {}, math_el('mo', {}, '-'), x)
    } else {
      const m = math_el('mo', {}, '*')
      return math_el('mrow', {}, dc(c), m, x)
    }
  } else {
    // degree ≥ 2.
    const x = math_el('msup', {}, math_el('mi', {}, 'x'), dc(BigInt(degree)))
    if (c === 1n) {
      return x
    } else if (c === -1n) {
      return math_el('mrow', {}, math_el('mo', {}, '-'), x)
    } else {
      const m = math_el('mo', {}, '*')
      return math_el('mrow', {}, dc(c), m, x)
    }
  }
}

const display_polynomial = (coefficients: bigint[]): Node => {
  const cs = coefficients
  const final_node = math_el('mrow', {})
  const terms = cs
    .map((c, index) => ({ c, degree: cs.length - index - 1 }))
    .filter(({ c }) => c !== 0n)

  if (terms.length === 0) {
    return math_el('mn', {}, '0')
  }

  for (const [index, { c, degree }] of terms.entries()) {
    if (index === 0) {
      final_node.appendChild(display_polynomial_term(c, degree))
    } else {
      final_node.appendChild(math_el('mo', {}, c < 0n ? '-' : '+'))
      final_node.appendChild(display_polynomial_term(c < 0n ? -c : c, degree))
    }
  }
  return final_node
}

// --- exact number helpers ---
// Helper functions for simplifying quadratic roots and for decimal
// approximations. Everything is done in BigInt: Z3's coefficients can exceed
// what a double holds exactly, the displayed radical must equal the root, not
// approximate it, and a decimal shown beside it must be right in every digit.
//
// Everything down to the "end of exact number helpers" line uses nothing from
// the rest of this file. src/review_ui_main.spec.ts compiles that stretch on
// its own to unit-test it (this file builds the page when imported, so it
// cannot be imported by a unit test). Keep it self-contained.
const big_abs = (n: bigint): bigint => n < 0n ? -n : n

// Floor of the square root of a non-negative integer, by Newton's iteration
// in BigInt. The number of steps grows with the logarithm of the size of n.
// (A floating-point first guess corrected in steps of 1 took time
// proportional to the square root of n for large n, and failed outright
// above the range of a double.)
const integer_sqrt = (n: bigint): bigint => {
  if (n < 2n) return n
  // 2^ceil(bits / 2) is at least the square root, and the iteration then
  // decreases to its floor.
  let x = 1n << BigInt((n.toString(2).length + 1) >> 1)
  for (;;) {
    const y = (x + n / x) >> 1n
    if (y >= x) return x
    x = y
  }
}

const DECIMAL_PLACES = 4
const DECIMAL_SCALE = 10n ** BigInt(DECIMAL_PLACES)
// From here up, Number.prototype.toFixed switches to exponent notation too.
const SCIENTIFIC_FROM = 10n ** 21n

// floor(n / d + 1/2) for n >= 0, d > 0.
const rounded_quotient = (n: bigint, d: bigint): bigint => (2n * n + d) / (2n * d)

// Decimal text of the exact rational n / d (d not zero), computed in BigInt
// so that no size of numerator or denominator can overflow or lose digits.
// Four decimals, as Number.prototype.toFixed(4) gives. Exponent notation
// (four decimals of mantissa) is used where four decimals would show no
// significant digit, i.e. for a nonzero value that would read 0.0000, and
// for values of 1e21 or more.
const rational_to_decimal_text = (n: bigint, d: bigint): string => {
  const sign = (n < 0n) !== (d < 0n) && n !== 0n ? '-' : ''
  const a = big_abs(n)
  const b = big_abs(d)
  if (a === 0n) {
    return `0.${'0'.repeat(DECIMAL_PLACES)}`
  }
  const fixed = rounded_quotient(a * DECIMAL_SCALE, b)
  if (fixed !== 0n && a < b * SCIENTIFIC_FROM) {
    const digits = fixed.toString().padStart(DECIMAL_PLACES + 1, '0')
    return `${sign}${digits.slice(0, -DECIMAL_PLACES)}.${digits.slice(-DECIMAL_PLACES)}`
  }
  // The exponent e has 10^e <= a / b < 10^(e + 1). Counting digits gives it
  // to within one.
  const at_least_power_of_ten = (e: number): boolean =>
    e >= 0 ? a >= b * 10n ** BigInt(e) : a * 10n ** BigInt(-e) >= b
  let exponent = a.toString().length - b.toString().length
  if (!at_least_power_of_ten(exponent)) {
    exponent -= 1
  }
  let mantissa = exponent >= 0
    ? rounded_quotient(a * DECIMAL_SCALE, b * 10n ** BigInt(exponent))
    : rounded_quotient(a * DECIMAL_SCALE * 10n ** BigInt(-exponent), b)
  if (mantissa >= 10n * DECIMAL_SCALE) {
    // Rounding carried to 10.0000.
    mantissa = DECIMAL_SCALE
    exponent += 1
  }
  const digits = mantissa.toString()
  return `${sign}${digits.slice(0, 1)}.${digits.slice(1)}e${exponent < 0 ? '-' : '+'}${Math.abs(exponent)}`
}

// The decimal text of minus the value (zero stays unsigned).
const negate_decimal_text = (text: string): string =>
  text.startsWith('-') ? text.slice(1) : /[1-9]/.test(text.split('e')[0]) ? `-${text}` : text

const gcd = (a: bigint, b: bigint): bigint => {
  a = big_abs(a)
  b = big_abs(b)
  while (b !== 0n) {
    const t = b
    b = a % b
    a = t
  }
  return a
}

const gcd3 = (a: bigint, b: bigint, c: bigint): bigint => gcd(gcd(a, b), c)

// Trial division stops here so a huge discriminant cannot freeze the page.
const SQUARE_FACTOR_TRIAL_LIMIT = 100_000n

// Returns [k, m] with n = k² * m exactly. m is square-free unless its only
// remaining square factors are larger than the trial limit.
const extractPerfectSquare = (n: bigint): [bigint, bigint] => {
  if (n <= 0n) return [0n, 0n]
  let k = 1n
  let m = n
  for (let i = 2n; i * i <= m && i <= SQUARE_FACTOR_TRIAL_LIMIT; i++) {
    const square = i * i
    while (m % square === 0n) {
      k *= i
      m /= square
    }
  }
  const root = integer_sqrt(m)
  if (root * root === m) {
    k *= root
    m = 1n
  }
  return [k, m]
}

type SimplifiedQuadratic = {
  // Represents (numeratorConstant + numeratorSqrtCoeff * √squareFree) / denominator
  numeratorConstant: bigint
  numeratorSqrtCoeff: bigint
  squareFree: bigint
  denominator: bigint
  // Decimal approximation of the value (see rational_to_decimal_text).
  decimalText: string
}

// Decimal text of (constant + sqrt_coeff * √radicand) / denominator, with
// denominator > 0 and radicand >= 0. The square root is taken in BigInt with
// enough extra digits that the result is right even when the two terms nearly
// cancel (a double loses every digit there).
const quadratic_decimal_text = (constant: bigint, sqrt_coeff: bigint, radicand: bigint, denominator: bigint): string => {
  const under_root = sqrt_coeff * sqrt_coeff * radicand
  // |constant + sqrt_coeff√radicand| is at least 1 / (|constant| + |sqrt_coeff|√radicand)
  // when it is not zero, so this many digits beyond the larger term leave
  // about twelve correct significant digits.
  const digits = Math.max(big_abs(constant).toString().length, Math.ceil(under_root.toString().length / 2)) + 12
  const scale = 10n ** BigInt(digits)
  const scaled_root = integer_sqrt(under_root * scale * scale)
  const numerator = constant * scale + (sqrt_coeff < 0n ? -scaled_root : scaled_root)
  return rational_to_decimal_text(numerator, denominator * scale)
}

// Simplify root number `index` (1 = smaller, 2 = larger) of ax² + bx + c.
const simplifyQuadraticRoot = (a: bigint, b: bigint, c: bigint, index: number): SimplifiedQuadratic => {
  // The root numbering below (index 1 takes -√) is for a positive leading
  // coefficient. Negating all three coefficients keeps the roots.
  if (a < 0n) {
    a = -a
    b = -b
    c = -c
  }
  if (a === 0n) {
    throw new Error('Leading coefficient is zero - not a quadratic')
  }
  const discriminant = b * b - 4n * a * c
  if (discriminant < 0n) {
    throw new Error('Negative discriminant - complex roots')
  }

  const [sqrtFactor, squareFree] = extractPerfectSquare(discriminant)
  // √discriminant = sqrtFactor * √squareFree

  // Root is (-b ± sqrtFactor * √squareFree) / (2a), and 2a is positive.
  const sign = index === 1 ? -1n : 1n
  let numeratorConstant = -b
  let numeratorSqrtCoeff = sign * sqrtFactor
  let denominator = 2n * a

  // Find GCD and simplify
  const g = gcd3(numeratorConstant, numeratorSqrtCoeff, denominator)
  if (g > 1n) {
    numeratorConstant /= g
    numeratorSqrtCoeff /= g
    denominator /= g
  }

  const decimalText = quadratic_decimal_text(numeratorConstant, numeratorSqrtCoeff, squareFree, denominator)

  return { numeratorConstant, numeratorSqrtCoeff, squareFree, denominator, decimalText }
}
// --- end of exact number helpers ---

const model_assignment_display = (ma: ModelAssignmentOutput): Node => {
  const quad_root_to_display = (aCoeff: bigint, bCoeff: bigint, cCoeff: bigint, index: number): Node => {
    assert(index === 1 || index === 2, `Expected root-obj index to equal 1 or 2!\nactual: ${index}`)
    const { numeratorConstant, numeratorSqrtCoeff, squareFree, denominator, decimalText } =
      simplifyQuadraticRoot(aCoeff, bCoeff, cCoeff, index)

    // Special case: discriminant is a perfect square (squareFree === 1) - result is rational
    if (squareFree === 1n) {
      const numerator = numeratorConstant + numeratorSqrtCoeff
      const common = gcd(numerator, denominator)
      const reduced_numerator = common > 1n ? numerator / common : numerator
      const reduced_denominator = common > 1n ? denominator / common : denominator
      if (reduced_denominator === 1n) {
        return math_el('mn', {}, reduced_numerator.toString())
      }
      return math_el('mfrac', {},
        math_el('mn', {}, reduced_numerator.toString()),
        math_el('mn', {}, reduced_denominator.toString()))
    }

    // Build the sqrt part: √squareFree or coefficient * √squareFree
    const sqrtPart = math_el('msqrt', {}, math_el('mn', {}, squareFree.toString()))
    const absSqrtCoeff = big_abs(numeratorSqrtCoeff)
    const sqrtTerm = absSqrtCoeff === 1n
      ? sqrtPart
      : math_el('mrow', {}, math_el('mn', {}, absSqrtCoeff.toString()), sqrtPart)

    // Build numerator: constant ± sqrt term
    let numerator: Node
    if (numeratorConstant === 0n) {
      // Just the sqrt term (possibly negated)
      numerator = numeratorSqrtCoeff < 0n
        ? math_el('mrow', {}, math_el('mo', {}, '-'), sqrtTerm)
        : sqrtTerm
    } else {
      const constPart = math_el('mn', {}, numeratorConstant.toString())
      const op = math_el('mo', {}, numeratorSqrtCoeff < 0n ? '-' : '+')
      numerator = math_el('mrow', {}, constPart, op, sqrtTerm)
    }

    // Build the exact form (with or without denominator)
    let exactForm: Node
    if (denominator === 1n) {
      exactForm = numerator
    } else {
      exactForm = math_el('mfrac', {}, numerator, math_el('mn', {}, denominator.toString()))
    }

    // Add decimal approximation
    const approx = math_el('mrow', {},
      math_el('mo', { style: 'padding-left: 0.3em' }, '≈'),
      math_el('mn', {}, decimalText))

    return math_el('mrow', {}, exactForm, approx)
  }
  const sub = (ma: ModelAssignmentOutput): Node => {
    if (ma.tag === 'literal') {
      return math_el('mi', {}, literal_text(ma))
    } else if (ma.tag === 'negative') {
      return math_el('mrow', {}, math_el('mo', {}, '-'), sub(ma.inner))
    } else if (ma.tag === 'rational') {
      return math_el('mfrac', {}, sub(ma.numerator), sub(ma.denominator))
    } else if (ma.tag === 'root-obj') {
      // Legacy case - extract numeric values from ModelAssignmentOutput
      const extractValue = (m: ModelAssignmentOutput): bigint => {
        if (m.tag === 'literal') return BigInt(literal_text(m))
        if (m.tag === 'negative' && m.inner.tag === 'literal') return -BigInt(literal_text(m.inner))
        throw new Error('Cannot extract numeric value from complex ModelAssignmentOutput')
      }
      return quad_root_to_display(extractValue(ma.a), extractValue(ma.b), extractValue(ma.c), ma.index)
    } else if (ma.tag === 'unknown') {
      return math_el('mtext', {}, unevaluated_value_text(ma.s))
    } else if (ma.tag === 'generic-root-obj') {
      const coefficients = exact_coefficients(ma)
      if (ma.degree === 2) {
        return quad_root_to_display(
          coefficients[0],
          coefficients[1],
          coefficients[2],
          ma.index)
      }
      return math_el('mrow', {}, math_el('mtext', {}, `Root #${ma.index} of `), math_el('mpadded', { lspace: '0.2em' }, display_polynomial(coefficients)))
    } else {
      return fallthrough('model_assignment_to_display', ma)
    }
  }

  return math_el('math', {}, sub(ma))
}

// Should be the same as the model display, just without the final column.
const truth_table_display = (tt: TruthTable): HTMLElement => {
  // One column per sentence-letter
  // Header has the form "A1 | A2 | ... | An | a_i | Assignment"

  const body = el('tbody', {})
  const head_row = el('tr', {})
  const head = el('thead', {}, head_row)
  const letters = Array.from(tt.letters())
  letters.forEach((l, idx) => {
    const isLast = idx === letters.length - 1
    head_row.appendChild(el('th', isLast ? { class: 'dv' } : {}, letter_string(l)))
  })
  head_row.appendChild(el('th', {}, state_id('i')))

  for (const state_index of tt.state_indices()) {  // rows
    const row = el('tr', {})
    letters.forEach((l, idx) => {
      const isLast = idx === letters.length - 1
      const letter_value = tt.letter_value_from_index(l, state_index)
      const value_string = letter_value ? '⊤' : '⊥'
      row.appendChild(el('td', isLast ? { class: 'dv' } : {}, value_string))
    })
    row.appendChild(tel(TestId.state_row.state(state_index), 'td', {}, state_id(state_index)))
    body.appendChild(row)
  }
  const e = el('table', {},
    head,
    body)
  return e
}

const has_probability_table = (tt: TruthTable): boolean => Array.from(tt.letters()).length > 0

const model_display = (tt: TruthTable, model_assignments: Record<number, ModelAssignmentOutput>): HTMLElement => {
  // One column per sentence-letter
  // Header has the form "A1 | A2 | ... | An | a_i | Assignment"

  const body = el('tbody', {})
  const head_row = el('tr', {})
  const head = el('thead', {}, head_row)
  const letters = Array.from(tt.letters())
  letters.forEach((l, idx) => {
    const isLast = idx === letters.length - 1
    head_row.appendChild(el('th', isLast ? { class: 'dv' } : {}, letter_string(l)))
  })
  head_row.appendChild(el('th', { class: 'dv' }, state_id('i')))
  head_row.appendChild(el('th', {}, 'Assignment'))

  for (const [i, ma] of Object.entries(model_assignments)) {  // rows
    const state_index = parseInt(i)
    const assignment_html = model_assignment_display(ma)
    const row = el('tr', {})
    letters.forEach((l, idx) => {
      const isLast = idx === letters.length - 1
      const letter_value = tt.letter_value_from_index(l, state_index)  // Scary parseInt!
      const value_string = letter_value ? '⊤' : '⊥'
      row.appendChild(el('td', isLast ? { class: 'dv' } : {}, value_string))
    })
    row.appendChild(tel(TestId.state_row.state(state_index), 'td', { class: 'dv' }, state_id(state_index)))
    row.appendChild(tel(TestId.state_row.value(state_index), 'td', {}, assignment_html))
    body.appendChild(row)
  }
  const e = tel(TestId.model_table, 'table', {},
    head,
    body)
  return e
}

// Values of the user's real variables. These are part of the model but are
// not rows of the probability table.
const variables_display = (variable_assignments: Record<string, ModelAssignmentOutput>): HTMLElement => {
  const body = el('tbody', {})
  const head = el('thead', {}, el('tr', {}, el('th', { class: 'dv' }, 'Variable'), el('th', {}, 'Value')))
  for (const name of Object.keys(variable_assignments).sort()) {
    body.appendChild(el('tr', {},
      el('td', { class: 'dv' }, math_el('math', {}, math_el('mi', {}, name))),
      tel(TestId.variable_value(name), 'td', {}, model_assignment_display(variable_assignments[name]))))
  }
  return tel(TestId.variable_table, 'table', { style: 'margin-top: 0.4em;' }, head, body)
}

const has_variables = (variable_assignments: Record<string, ModelAssignmentOutput>): boolean =>
  Object.keys(variable_assignments).length > 0

type ModelFinderState2 =
  | { tag: 'waiting' }
  | { tag: 'looking', truth_table: TruthTable, abort_controller: AbortController }
  // `timed_out_after_seconds`: the search ended because the time limit ran
  // out. `cancelled_by_user`: it ended because Cancel was pressed.
  | { tag: 'finished', truth_table: TruthTable, solver_output: PrSATResult, timed_out_after_seconds?: number, cancelled_by_user?: true }
  | { tag: 'invalidated', last: ModelFinderState2 }
  | { tag: 'exception', message: string }

type ModelFinderDisplay = {
  element: HTMLElement
  state: rEditable<ModelFinderState2>
  start_search_solver: (solver: WrappedSolver, constraints: Constraint[], is_regular: boolean) => Promise<void>
  invalidate: () => void
}

const display_constraint_or_real_expr = (e: ConstraintOrRealExpr, wrap_in_math_element: boolean): Element => {
  if (e.tag === 'constraint') {
    return constraint_to_html(e.constraint, wrap_in_math_element)
  } else {
    return real_expr_to_html(e.real_expr, wrap_in_math_element)
  }
}

type ModelEvaluator = {
  element: HTMLElement
  refresh: () => Promise<void>
}

// The exact rational value n / d of a model assignment built from integer or
// decimal literals, negation and division. Undefined for anything else (an
// irrational root) and for a zero denominator.
const model_assignment_to_rational = (ma: ModelAssignmentOutput): { n: bigint, d: bigint } | undefined => {
  if (ma.tag === 'literal') {
    // The exact digits, not the double in `value`.
    const match = /^([0-9]+)(?:\.([0-9]+))?$/.exec(literal_text(ma))
    if (match === null) {
      return undefined
    }
    const fraction_digits = match[2] ?? ''
    return { n: BigInt(`${match[1]}${fraction_digits}`), d: 10n ** BigInt(fraction_digits.length) }
  } else if (ma.tag === 'negative') {
    const inner = model_assignment_to_rational(ma.inner)
    return inner === undefined ? undefined : { n: -inner.n, d: inner.d }
  } else if (ma.tag === 'rational') {
    const numerator = model_assignment_to_rational(ma.numerator)
    const denominator = model_assignment_to_rational(ma.denominator)
    if (numerator === undefined || denominator === undefined || denominator.n === 0n) {
      return undefined
    }
    return { n: numerator.n * denominator.d, d: numerator.d * denominator.n }
  } else {
    return undefined
  }
}

// Decimal text of a model assignment, for the Decimals view. Undefined when
// there is none to give (roots of polynomials of degree above 2), in which
// case the exact form stays on screen.
const model_assignment_to_decimal_text = (ma: ModelAssignmentOutput): string | undefined => {
  const rational = model_assignment_to_rational(ma)
  if (rational !== undefined) {
    return rational_to_decimal_text(rational.n, rational.d)
  } else if (ma.tag === 'negative') {
    const inner = model_assignment_to_decimal_text(ma.inner)
    return inner === undefined ? undefined : negate_decimal_text(inner)
  } else if (ma.tag === 'root-obj') {
    const [a, b, c] = [ma.a, ma.b, ma.c].map(model_assignment_to_rational)
    if (a === undefined || b === undefined || c === undefined || a.d !== 1n || b.d !== 1n || c.d !== 1n || a.n === 0n || b.n * b.n - 4n * a.n * c.n < 0n) {
      return undefined
    }
    return simplifyQuadraticRoot(a.n, b.n, c.n, ma.index).decimalText
  } else if (ma.tag === 'generic-root-obj' && ma.degree === 2) {
    const [a, b, c] = exact_coefficients(ma)
    if (a === 0n || b * b - 4n * a * c < 0n) {
      return undefined
    }
    return simplifyQuadraticRoot(a, b, c, ma.index).decimalText
  } else {
    return undefined
  }
}

const fancy_evaluator_result_to_display = (output: FancyEvaluatorOutput, decimals: boolean = false): Node => {
  if (output.tag === 'result') {
    if (decimals) {
      const decimal_text = model_assignment_to_decimal_text(output.result)
      if (decimal_text !== undefined) {
        return math_el('mn', {}, decimal_text)
      }
    }
    return model_assignment_display(output.result)
  } else if (output.tag === 'bool-result') {
    const value = math_el('mtext', {}, output.result ? '⊤' : '⊥')
    if (output.undefined_terms) {
      // An undefined term makes its own comparison (and any negation around
      // it) false. Say so, since the bare truth value can look surprising.
      return math_el('mrow', {}, value, math_el('mtext', { class: 'undefined-note' }, ` ${Constants.UNDEFINED_TERM_NOTE}`))
    }
    return value
  } else if (output.tag === 'undeclared-vars') {
    const fv_str = [...output.variables.real, ...output.variables.sentence].map((v) => {
      if (typeof v === 'string') {
        return v
      } else {
        return letter_string(v)
      }
    }).join(', ')
    return math_el('mtext', { class: 'error' }, `Undeclared variables: ${fv_str}`)
  } else if (output.tag === 'div0') {
    return math_el('mtext', { class: 'error' }, Constants.DIV0)
  } else if (output.tag === 'not-evaluated') {
    // No value is known (time ran out, Z3 left it undecided, or the solver
    // was restarted). `message` completes the sentence "This ...".
    return math_el('mtext', { class: 'error' }, `This ${output.message}.`)
  } else {
    return fallthrough('fancy_evaluator_result_to_display', output)
  }
}

const model_evaluators = (
  state_box: Editable<ModelFinderState2>,
  model_assignments: rEditable<{ truth_table: TruthTable, values: Record<number, ModelAssignmentOutput> } | undefined>,
): ModelEvaluator => {
  const show_decimals = new Editable(false)

  const display_constraint_or_real_expr_with_evaluation = async (e: ConstraintOrRealExpr): Promise<Element> => {
    const d = display_constraint_or_real_expr(e, false)
    const assignments = model_assignments.get()
    if (assignments === undefined) {
      return d
    } else {
      const state = state_box.get()
      const [tt, solve_result]: [TruthTable | undefined, WrappedSolverResult] =
        state.tag === 'finished' ? [state.truth_table, state.solver_output.solver_output]
        : state.tag === 'invalidated' && state.last.tag === 'finished' ? [state.last.truth_table, state.last.solver_output.solver_output]
        : [undefined, { status: 'unknown' }]
      if (solve_result.status !== 'sat' || tt === undefined) {
        const result_html = math_el('mtext', { class: 'error' }, Constants.NO_MODEL)
        return math_el('math', {},
          d,
          math_el('mo', { class: 'yields' }, '⟾'),
          result_html)
      }

      const result = await solve_result.evaluate(tt, e)

      const result_html = fancy_evaluator_result_to_display(result, show_decimals.get())
      return math_el('math', {},
        d,
        math_el('mo', { class: 'yields' }, '⟾'),
        result_html)
    }
  }

  const test_ids = TestId.generic_multi_input('eval')
  const eval_block = new InputBlockLogic<ConstraintOrRealExpr, SplitInput>(
    parse_constraint_or_real_expr,
    (logic) => split_input(logic, display_constraint_or_real_expr_with_evaluation, Constants.EVALUATOR_INPUT_PLACEHOLDER, test_ids.split, Constants.CONSTRAINT_OR_REAL_EXPR_INPUT_INSTRUCTIONS))
  const decimals_button = el('input', { type: 'button', value: 'Decimals', style: 'margin-left: 0.4em;' }) as HTMLButtonElement
  decimals_button.onclick = () => {
    show_decimals.set(!show_decimals.get())
  }
  const mi = generic_input_block(eval_block, Constants.BATCH_EVALUATOR_INPUT_PLACEHOLDER, test_ids, [decimals_button])

  const refresh = async () => {
    for (const input of eval_block.get_inputs()) {
      // A pending input has newer text in its textbox than in `text`; its own
      // debounce will re-evaluate it. Re-setting `text` here would erase what
      // the user is typing.
      if (input.get_output().tag === 'pending') {
        continue
      }
      await input.text.set(input.text.get())
    }
  }

  show_decimals.watch((decimals) => {
    decimals_button.value = decimals ? 'Fractions' : 'Decimals'
    refresh().catch((e) => { console.error('decimals toggle refresh failed', e) })
  })

  const element = el('div', { class: 'model-evaluators' },
    el('h2', { style: 'font-size: 1em; font-weight: normal; margin: 0 0 0.4em 0;' }, 'Evaluate model'),
    mi.element,
  )
  return { element, refresh  }
}

const seconds_to_hms = (total_seconds: number): { h: number, m: number, s: number } => {
  const ts = Math.floor(total_seconds)

  let leftover = ts
  const h = Math.floor(leftover / 3600)
  leftover -= h * 3600
  const m = Math.floor(leftover / 60)
  leftover -= m * 60
  const s = leftover

  return { h, m, s }
}

const seconds_to_time_string = (total_seconds: number) => {
  const { h: hours, m: minutes, s: seconds } = seconds_to_hms(total_seconds)
  let split_str: string[] = []

  if (hours > 0) {
    split_str.push(`${hours}h`)
  }
  if (minutes > 0) {
    split_str.push(`${minutes}m`)
  }
  if (seconds > 0) {
    split_str.push(`${seconds}s`)
  }

  return split_str.length === 0 ? '0s' : split_str.join(', ')
}

// Whole seconds meant by the text of the Timeout box, kept inside the allowed
// range. Number() reads every form a number box accepts ('1e2' is 100, where
// parseInt read 1); an empty or unreadable box means the default.
const TIMEOUT_MIN_SECS = 1
const TIMEOUT_MAX_SECS = 3600
const timeout_seconds_from_text = (text: string, default_secs: number): number => {
  const parsed = text.trim() === '' ? NaN : Number(text)
  const seconds = Number.isFinite(parsed) ? Math.round(parsed) : default_secs
  return Math.max(TIMEOUT_MIN_SECS, Math.min(seconds, TIMEOUT_MAX_SECS))
}

// `sync` makes the box and `timeout_ms` agree: it normalizes what the box
// shows and stores that value. It runs on 'change', and again wherever the box
// can have changed without a 'change' event (see sync_controls).
const timeout = (timeout_ms: Editable<number>): { element: HTMLElement, sync: () => void } => {
  const default_secs = Math.round(timeout_ms.get() / 1000)

  const si = tel(TestId.timeout.seconds, 'input', { style: 'margin-right: 0.5ch; width: 5ch;', type: 'number', min: TIMEOUT_MIN_SECS.toString(), max: TIMEOUT_MAX_SECS.toString(), value: default_secs.toString(), autocomplete: 'off' }) as HTMLInputElement

  const sync = () => {
    const seconds = timeout_seconds_from_text(si.value, default_secs)
    if (si.value !== seconds.toString()) {
      si.value = seconds.toString()
    }
    if (timeout_ms.get() !== seconds * 1000) {
      timeout_ms.set(seconds * 1000)
    }
  }

  si.onchange = sync

  const element = tel(TestId.timeout.id, 'div', { style: 'display: inline;' },
    el('label', {}, si, 'seconds'),
  )
  return { element, sync }
}

// Counts the displayed seconds down to zero and stops there. It is display
// only: ending a search at its time limit is the solver's job, and the page's
// last resort is the separate backstop in model_finder_display.
const timeout_countdown = (timeout_seconds: Editable<number>): { cancel: () => void } => {
  assert(timeout_seconds.get() >= 0, 'Start of timeout countdown is < 0 for some reason!')

  const cancel = () => {
    clearInterval(interval)
  }

  const interval = setInterval(() => {
    if (timeout_seconds.get() <= 0) {
      cancel()
    } else {
      timeout_seconds.set(timeout_seconds.get() - 1)
    }
  }, 1000)

  return { cancel }
}

const timeout_element = (timeout_seconds: Editable<number>): { element: HTMLElement, start: (timeout: number) => void, cancel: () => void } => {
  const e = el('span', { 'aria-hidden': 'true' }, seconds_to_time_string(timeout_seconds.get()))
  timeout_seconds.watch((seconds_left) => {
    e.innerHTML = ''
    e.append(seconds_to_time_string(seconds_left))
  })

  let countdown: { cancel: () => void } | undefined = undefined

  return {
    element: e,
    start: (timeout: number) => {
      countdown?.cancel()
      timeout_seconds.set(timeout)
      countdown = timeout_countdown(timeout_seconds)
    },
    cancel: () => {
      countdown?.cancel()
    },
  }
}

// "Save table as image": the image library's canvas is at most this many
// pixels a side. A table taller than this on the page cannot be saved at one
// image pixel per page pixel. A plain row is about 43 pixels tall, which puts
// the limit near 380 rows: 8 sentence letters (256 rows) fit, 9 do not.
const TABLE_IMAGE_MAX_SIDE_PX = 16384
const TABLE_IMAGE_ROWS_THAT_FIT = 256

// The translated constraints are written out on the page only up to this
// many states (8 sentence letters). Past it each one is a quotient of sums of
// hundreds or thousands of states: for 12 letters the panel held 230,000
// elements and froze the page for seconds. They are then rendered on request,
// and "Save translated constraints" always has them all.
const TRANSLATED_SHOWN_MAX_STATES = 256

// How long after the time limit the page itself ends a search that the solver
// has not ended. The solver normally reports the limit within about a second
// and a half of it; this only catches a solver that fails to.
const TIME_LIMIT_BACKSTOP_MS = 5000

// What to show when Z3 itself died (stack overflow, out of memory, abort):
// the solver's message then starts with SOLVER_FAILED_PREFIX. Undefined for
// any other message.
const solver_failure_text = (message: string): string | undefined => {
  if (!message.startsWith(SOLVER_FAILED_PREFIX)) {
    return undefined
  }
  const reason = message.trim()
  const sentence = /[.!?]$/.test(reason) ? reason : `${reason}.`
  return `${sentence} Try a smaller problem; the solver has been restarted.`
}

// Whether the state is a search that ended because Z3 itself died, which the
// status line then reports (see solver_failure_text).
const is_solver_failure = (state: ModelFinderState2): boolean =>
  state.tag === 'exception' ? solver_failure_text(state.message) !== undefined
  : state.tag === 'finished' && state.solver_output.solver_output.status === 'exception' && solver_failure_text(state.solver_output.solver_output.message) !== undefined

const model_finder_display = (constraint_block: InputBlockLogic<Constraint, SplitInput>): ModelFinderDisplay => {
  const state2 = new Editable<ModelFinderState2>({ tag: 'waiting' })
  const model_container = el('div', { class: 'model-container' })
  // role="status" makes screen readers announce the line whenever it changes
  // (search started, result, cancelled). The countdown inside it is hidden
  // from them, or it would be read out every second.
  const state_display = tel(TestId.state_display_id, 'div', { role: 'status', 'aria-live': 'polite' })
  const status_container = el('div', { style: 'margin-top: 0.4em;' }, state_display)
  // Set when a search is started with the keyboard focus on Find Model, which
  // disables itself for the search and so loses the focus.
  let return_focus_to_find_model = false
  const left_side = el('div', { class: 'model-left' },
    model_container,
  )
  const z3_state2 = new Editable<Z3SolverState>({ tag: 'loading' })
  const model_assignments2 = new Editable<{ truth_table: TruthTable, values: Record<number, ModelAssignmentOutput> } | undefined>(undefined)
  const evaluators = model_evaluators(state2, model_assignments2)
  const right_side = el('div', {},
    // evaluators.element,  // Will be added in the state watcher.
  )
  const split_view = el('div', { class: 'model-split' },
    left_side,
    right_side,
  )
  const constraints_view = el('div', { class: 'translated-constraints', style: 'margin-top: 0.4em;' })

  const generate_button = tel(TestId.find_model, 'input', { type: 'button', value: Constants.FIND_MODEL_BUTTON_LABEL, class: 'generate' }) as HTMLButtonElement
  const cancel_button = tel(TestId.cancel_id, 'input', { type: 'button', value: Constants.CANCEL_BUTTON_LABEL, style: 'margin-top: 0.4em;' }) as HTMLButtonElement
  const z3_status_container = tel(TestId.z3_status, 'div', { style: 'margin-bottom: 0.4em;' })
  const is_regular = new Editable(false)
  const regular_toggle = tel(TestId.regular_toggle, 'input', { type: 'checkbox', style: 'margin-left: 0.4em;', autocomplete: 'off' }, 'Regular') as HTMLInputElement
  const timeout_ms = new Editable(Constants.DEFAULT_SOLVE_TIMEOUT_MS)
  const { element: timeout_input, sync: sync_timeout } = timeout(timeout_ms)
  const generate_line = el('div', { style: 'display: flex;' },
    generate_button,
    el('div', { style: 'display: flex; flex-direction: column; margin-left: 0.4em;' },
      el('label', {},
        'Regular:',
        regular_toggle,
      ),
      el('label', { style: 'display: flex;' },
        el('span', { style: 'margin-right: 1ch;' }, 'Timeout:'),
        timeout_input,
      ),
    ),
  )
  
  // The single place that decides whether Find Model can be clicked: Z3 must
  // be loaded, no search may be running, and there must be at least one
  // constraint with every row parsed.
  const update_generate_button = (): void => {
    const constraints = constraint_block.get_output()
    generate_button.disabled =
      z3_state2.get().tag !== 'ready' ||
      state2.get().tag === 'looking' ||
      constraints === undefined ||
      constraints.length === 0
  }

  const set_all_constraints = () => {
    invalidate()
    update_generate_button()
  }

  is_regular.watch(() => {
    invalidate()
  })

  constraint_block.on_ready(() => {
    set_all_constraints()
  })
  // The Regular box and the Timeout box are the settings: `is_regular` and
  // `timeout_ms` must always equal what they show. A browser that reloads the
  // page from history (Back, a restored or discarded tab) can put old values
  // back into form controls without firing 'change', so the controls are read
  // again when the page is shown and at every Find Model click. They also
  // carry autocomplete="off", which asks the browser not to restore them.
  const sync_controls = (): void => {
    if (is_regular.get() !== regular_toggle.checked) {
      is_regular.set(regular_toggle.checked)
    }
    sync_timeout()
  }
  regular_toggle.addEventListener('change', sync_controls)
  window.addEventListener('pageshow', sync_controls)

  // A retry creates a new wrapper, so controls must look up the current
  // solver instead of closing over the one from the first successful load.
  const load_engine = async () => {
    z3_state2.set({ tag: 'loading' })
    try {
      if (!window.crossOriginIsolated || typeof SharedArrayBuffer === 'undefined') {
        throw new Error('Z3 needs cross-origin isolation. Open the app directly over HTTPS.')
      }
      return await init_z3()
    } catch (error) {
      z3_state2.set({ tag: 'error', message: error instanceof Error ? error.message : String(error) })
      return undefined
    }
  }
  const start_engine = async (): Promise<void> => {
    const engine = await load_engine()
    if (engine === undefined) return
    const solver = new WrappedSolver(engine, async () => {
      const fresh = await load_engine()
      if (fresh !== undefined) z3_state2.set({ tag: 'ready', solver })
      return fresh
    })
    z3_state2.set({ tag: 'ready', solver })
  }
  void start_engine()

  z3_state2.watch((state) => {
    z3_status_container.innerHTML = ''
    z3_status_container.style.color = ''
    if (state.tag === 'loading') {
      z3_status_container.append('Loading Z3...')
    } else if (state.tag === 'ready') {
      // Z3 also becomes ready again after a cancel reloads it. Only the
      // initial 'waiting' display needs refreshing; a finished result (such
      // as "Solve was cancelled") must stay as it is.
      if (state2.get().tag === 'waiting') {
        invalidate()
      }
    } else if (state.tag === 'error') {
      const advice = /out of memory|could not allocate memory/i.test(state.message)
        ? 'Try closing and re-opening the tab or window.'
        : 'Check your connection and try again, or reload the page.'
      const reload_button = el('input', { type: 'button', value: 'Reload page', style: 'margin-left: 0.4em;' }) as HTMLButtonElement
      reload_button.onclick = () => { window.location.reload() }
      const retry = el('button', { type: 'button' }, 'Retry loading Z3')
      retry.onclick = () => { void start_engine() }
      z3_status_container.append(`The Z3 solver could not be loaded (${state.message}). ${advice}`, retry, reload_button)
      z3_status_container.style.color = 'red'
    } else {
      fallthrough('model_finder_display.z3_state2.watch', state)
    }
    update_generate_button()
  }).call()

  // Who ended the running search, when it was not the solver: the user
  // (Cancel) or the page's time-limit backstop. Reset when a search starts.
  let stopped_by: 'user' | 'time-limit' | undefined = undefined

  const cancel = (abort_controller: AbortController) => {
    stopped_by = 'user'
    state_display.innerHTML = ''
    state_display.append(Constants.CANCELLING)
    abort_controller.abort()
  }

  // Last resort for a search that is still running well past its time limit.
  // Nobody cancelled, so the result is reported as the time limit.
  const stop_at_backstop = (abort_controller: AbortController) => {
    const state = state2.get()
    if (state.tag !== 'looking' || state.abort_controller !== abort_controller || abort_controller.signal.aborted) {
      return
    }
    stopped_by = 'time-limit'
    abort_controller.abort()
  }

  generate_button.addEventListener('click', () => {
    const engine = z3_state2.get()
    if (engine.tag !== 'ready') return
    assert(state2.get().tag !== 'looking', 'Trying to generate another model while looking for stuff!')
    return_focus_to_find_model = document.activeElement === generate_button
    sync_controls()
    const constraints = assert_exists(constraint_block.get_output(), 'Generate button clicked but not all constraints ready!')
    void start_search_solver(engine.solver, constraints, is_regular.get())
  })
  cancel_button.onclick = () => {
    const state = state2.get()
    if (state.tag !== 'looking') {
      cancel_button.disabled = true
      return
    }
    cancel(state.abort_controller)
  }

  const start_search_solver = async (solver: WrappedSolver, constraints: Constraint[], is_regular: boolean): Promise<void> => {
    try {
      const truth_table = new TruthTable(variables_in_constraints(constraints))
      const abort_controller = new AbortController()
      const used_timeout_ms = timeout_ms.get()
      const started_at = performance.now()
      stopped_by = undefined
      // The rows as they are when the search starts. invalidate() ignores
      // changes while a search runs, so they are compared again at the end.
      const solved_fields = constraint_block.get_fields().join('\n')
      state2.set({ tag: 'looking', truth_table, abort_controller })
      model_container.innerHTML = ''
      if (has_probability_table(truth_table)) {
        model_container.appendChild(truth_table_display(truth_table))
      }
      const result = await pr_sat_wrapped(solver, truth_table, constraints, {
        regular: is_regular,
        timeout_ms: used_timeout_ms,
        abort_signal: abort_controller.signal,
        onTranslated: (translated) => {
          constraints_view.innerHTML = ''
          const list = el('div', {})
          const show_all = () => {
            list.innerHTML = ''
            for (const constraint of translated) {
              const e = constraint_to_html(constraint, true)
              list.appendChild(el('div', { style: 'margin-top: 0.4em;' }, e))
            }
          }
          const n_states = Array.from(truth_table.state_indices()).length
          if (n_states <= TRANSLATED_SHOWN_MAX_STATES) {
            show_all()
          } else {
            const show_button = el('input', { type: 'button', value: 'Show translated constraints (may be slow)', style: 'margin-left: 0.4em;' }) as HTMLButtonElement
            show_button.onclick = show_all
            list.appendChild(el('div', { style: 'margin-top: 0.4em;' },
              `The translated constraints are not shown for this many states (${n_states}): they are very long. "Save translated constraints" saves all of them.`,
              show_button))
          }
          constraints_view.appendChild(list)
        }
      })
      // The time limit ended the search when the solver says so ('unknown'
      // with reason 'timeout', or 'unknown' at or within a moment of the
      // limit), or when the page's backstop had to end it. "Cancelled" is
      // only for a search the user cancelled.
      const output = result.solver_output
      const timed_out =
        (output.status === 'unknown' && (output.reason === 'timeout' || performance.now() - started_at >= used_timeout_ms - 250)) ||
        (output.status === 'cancelled' && stopped_by === 'time-limit')
      state2.set(timed_out
        ? { tag: 'finished', truth_table, solver_output: result, timed_out_after_seconds: Math.round(used_timeout_ms / 1000) }
        : output.status === 'cancelled' && stopped_by === 'user'
        ? { tag: 'finished', truth_table, solver_output: result, cancelled_by_user: true }
        : { tag: 'finished', truth_table, solver_output: result })
      // The rows can be replaced while the search runs (a file load whose
      // text arrives after the click). The result is then for rows that are
      // no longer shown, so it must not be presented as current. The same
      // goes for a Regular box that no longer shows what was solved.
      if (constraint_block.get_fields().join('\n') !== solved_fields || regular_toggle.checked !== is_regular) {
        invalidate()
      }

      // Add save buttons at the top (constraints already displayed by onTranslated callback)
      // These buttons always appear regardless of solver result
      const save_translated_constraints_button = el('input', { type: 'button', value: 'Save translated constraints' })
      save_translated_constraints_button.onclick = () =>
        download(result.constraints.translated.map(constraint_to_string).join('\n'), 'translated.txt', 'text/plain')

      const save_smtlib_button = el('input', { type: 'button', value: 'Save SMTLIB input', style: 'margin-left: 0.4em;' })
      save_smtlib_button.onclick = () =>
        download(result.smtlib_input, 'smtlib.txt', 'text/plain')

      const result_save_button_bar = el('div', {},
        el('div', {}, save_translated_constraints_button, save_smtlib_button),
      )

      // Only add the table image button if we have a SAT result (model/table exists)
      if (result.solver_output.status === 'sat' && has_probability_table(truth_table)) {
        const save_table_image_button = el('input', { type: 'button', value: 'Save table as image' }) as HTMLButtonElement
        const save_table_image_message = el('span', { class: 'error', role: 'status', style: 'margin-left: 0.4em;' })
        save_table_image_button.onclick = async () => {
          save_table_image_message.textContent = ''
          // The image library draws on one canvas of at most
          // TABLE_IMAGE_MAX_SIDE_PX pixels a side and shrinks a larger picture
          // to fit. Past one image pixel per page pixel the text is no longer
          // readable, and rendering such a table freezes the page for tens of
          // seconds (or fails), so it is refused before any work is done.
          const padding_px = 20
          const longest_side_px = Math.max(model_container.offsetWidth, model_container.offsetHeight + padding_px)
          if (longest_side_px > TABLE_IMAGE_MAX_SIDE_PX) {
            const n_rows = Array.from(truth_table.state_indices()).length
            save_table_image_message.textContent = `This table is too large to save as a readable image (${n_rows} rows). Tables of up to about ${TABLE_IMAGE_ROWS_THAT_FIT} rows can be saved.`
            return
          }
          const originalPadding = model_container.style.paddingBottom
          save_table_image_button.disabled = true
          try {
            // Add temporary padding to prevent cutoff
            model_container.style.paddingBottom = `${padding_px}px`

            const dataUrl = await htmlToImage.toPng(model_container, {
              backgroundColor: '#ffffff',
              pixelRatio: 2, // Higher quality
            })

            const a = document.createElement('a')
            a.href = dataUrl
            a.download = 'probability_table.png'
            document.body.appendChild(a)
            a.click()
            document.body.removeChild(a)
          } catch (e: any) {
            // The library can reject with an Event, which has no message.
            console.error('Failed to save table as image:', e)
            save_table_image_message.textContent = `The table could not be saved as an image (${typeof e?.message === 'string' ? e.message : 'the image could not be drawn'}).`
          } finally {
            model_container.style.paddingBottom = originalPadding
            save_table_image_button.disabled = false
          }
        }
        save_table_image_button.style.marginTop = '0.4em'
        result_save_button_bar.appendChild(el('div', {}, save_table_image_button, save_table_image_message))
      }

      constraints_view.insertBefore(result_save_button_bar, constraints_view.firstChild)
    }
    catch (e: any) {
      state_display.innerHTML = ''
      state2.set({ tag: 'exception', message: typeof e?.message === 'string' ? e.message : String(e) })
      console.error(e?.stack ?? e)
    }
  }

  const invalidate = (): void => {
    const last_state = state2.get()
    if (last_state.tag === 'invalidated') {
      // do nothing!
    } else if (last_state.tag === 'looking') {
      // Don't invalidate while a search is in progress (e.g., during Z3 reinitialize on cancel)
    } else if (last_state.tag === 'finished') {
      state2.set({ tag: 'invalidated', last: last_state })
    } else {
      state2.set({ tag: 'waiting' })
    }
  }

  const model_part = el('div', {},
    status_container,
    split_view,
    constraints_view,
  )

  const element = el('div', { class: 'model-finder' },
    z3_status_container,
    generate_line,
    cancel_button,
    model_part,
  )

  const timeout_seconds = new Editable(0)
  const { element: timeout_countdown_element, start: start_countdown, cancel: cancel_countdown } = timeout_element(timeout_seconds)
  let backstop_timer: ReturnType<typeof setTimeout> | undefined = undefined

  state2.watch((state, last_state) => {
    // Logic
    if (state.tag === 'finished') {
      if (state.solver_output.solver_output.status === 'sat') {
        if (has_probability_table(state.truth_table) || has_variables(state.solver_output.solver_output.variable_assignments)) {
          model_assignments2.set({ truth_table: state.truth_table, values: state.solver_output.solver_output.state_assignments })
          void evaluators.refresh().catch((error) => console.error('Unable to refresh model evaluators', error))
        } else {
          model_assignments2.set(undefined)
        }
      } else {
        // unsat, unknown, cancelled or exception: there is no model.
        model_assignments2.set(undefined)
      }
    } else if (state.tag === 'exception') {
      model_assignments2.set(undefined)
    } else if (last_state?.tag !== 'looking' && state.tag === 'looking') {
      start_countdown(timeout_ms.get() / 1000)
      const abort_controller = state.abort_controller
      clearTimeout(backstop_timer)
      backstop_timer = setTimeout(() => { stop_at_backstop(abort_controller) }, timeout_ms.get() + TIME_LIMIT_BACKSTOP_MS)
      void evaluators.refresh().catch((error) => console.error('Unable to refresh model evaluators', error))
    }
    if (last_state?.tag === 'looking' && state.tag !== 'looking') {
      cancel_countdown()
      clearTimeout(backstop_timer)
    }
    
    // Display

    model_part.classList.remove('invalidated')
    cancel_button.disabled = true
    regular_toggle.disabled = state.tag === 'looking'
    for (const input of timeout_input.getElementsByTagName('input')) {
      input.disabled = state.tag === 'looking'
    }
    if (state.tag === 'waiting') {
      right_side.innerHTML = ''
      state_display.innerHTML = ''
      state_display.append('No model to display.')
      model_part.classList.add('invalidated')
      model_container.innerHTML = ''
      constraints_view.innerHTML = ''
    } else if (state.tag === 'looking') {
      state_display.innerHTML = ''
      state_display.append(Constants.SEARCH)
      state_display.append(' ')
      state_display.appendChild(timeout_countdown_element)
      cancel_button.disabled = false
    } else if (state.tag === 'finished') {
      // Only a SAT result has a model to evaluate.
      right_side.innerHTML = ''
      if (state.solver_output.solver_output.status === 'sat') {
        state_display.innerHTML = ''
        state_display.append(Constants.SAT)
        model_container.innerHTML = ''
        const variable_assignments = state.solver_output.solver_output.variable_assignments
        if (has_probability_table(state.truth_table)) {
          model_container.appendChild(model_display(state.truth_table, state.solver_output.solver_output.state_assignments))
        }
        if (has_variables(variable_assignments)) {
          model_container.appendChild(variables_display(variable_assignments))
        }
        if (has_probability_table(state.truth_table) || has_variables(variable_assignments)) {
          right_side.appendChild(evaluators.element)
        }
      } else if (state.solver_output.solver_output.status === 'unsat') {
        state_display.innerHTML = ''
        state_display.append(Constants.UNSAT)
      } else if (state.solver_output.solver_output.status === 'unknown') {
        state_display.innerHTML = ''
        const reason = state.solver_output.solver_output.reason
        if (state.timed_out_after_seconds !== undefined) {
          state_display.append(Constants.unknown_after_timeout(state.timed_out_after_seconds))
        } else if (reason !== undefined && reason !== '' && reason !== 'unknown') {
          state_display.append(`${Constants.UNKNOWN} (Z3 reports: ${reason})`)
        } else {
          state_display.append(Constants.UNKNOWN)
        }
      } else if (state.solver_output.solver_output.status === 'cancelled') {
        state_display.innerHTML = ''
        if (state.cancelled_by_user) {
          state_display.append(Constants.CANCELLED)
        } else if (state.timed_out_after_seconds !== undefined) {
          // The page's backstop ended a search that ran past its limit.
          state_display.append(Constants.unknown_after_timeout(state.timed_out_after_seconds))
        } else {
          // Ended without an answer, and nobody pressed Cancel.
          state_display.append(Constants.UNKNOWN)
        }
      } else if (state.solver_output.solver_output.status === 'exception') {
        state_display.innerHTML = ''
        const message = state.solver_output.solver_output.message
        state_display.appendChild(el('span', {}, solver_failure_text(message) ?? `Exception! ${message}`))
      } else {
        fallthrough('model_finder_display.state2.watch', state.solver_output.solver_output)
      }
    } else if (state.tag === 'invalidated') {
      state_display.innerHTML = ''
      state_display.append('No up-to-date model to display')
      model_part.classList.add('invalidated')
    } else if (state.tag === 'exception') {
      state_display.innerHTML = ''
      const failure_text = solver_failure_text(state.message)
      state_display.appendChild(failure_text !== undefined
        ? el('span', { style: 'color: red;' }, failure_text)
        : el('span', { style: 'color: red;' },
          tel(TestId.exception_id, 'span', {}, 'Exception! '),
          state.message))
      // A failed solve has no model. Remove whatever an earlier solve left on
      // screen so it cannot be mistaken for the current result.
      model_container.innerHTML = ''
      right_side.innerHTML = ''
      if (last_state?.tag !== 'looking') {
        constraints_view.innerHTML = ''
      }
    } else {
      fallthrough('model_finder_display.state.watch', state)
    }
    update_generate_button()

    if (last_state?.tag === 'looking' && state.tag !== 'looking') {
      // Give the focus back to Find Model if the search took it away and the
      // user has not put it anywhere else since.
      if (return_focus_to_find_model && !generate_button.disabled && (document.activeElement === null || document.activeElement === document.body)) {
        generate_button.focus({ preventScroll: true })
      }
      return_focus_to_find_model = false
    }
  })

  return { element, state: state2, start_search_solver, invalidate }
}

type Z3SolverState =
  | { tag: 'loading' }
  | { tag: 'ready', solver: WrappedSolver }
  | { tag: 'error', message: string }

const main = (): HTMLElement => {
  const test_ids = TestId.generic_multi_input('constraints')
  const constraint_block = new InputBlockLogic<Constraint, SplitInput>(
    parse_constraint,
    (logic) => split_input(logic, async (c) => constraint_to_html(c, true), Constants.CONSTRAINT_INPUT_PLACEHOLDER, test_ids.split))

  const mi = generic_input_block(constraint_block, Constants.BATCH_CONSTRAINT_INPUT_PLACEHOLDER, test_ids)
  const model_finder = model_finder_display(constraint_block)

  model_finder.state.watch((state, last_state) => {
    if (last_state?.tag !== 'looking' && state.tag === 'looking') {
      mi.set_disabled(true)
    } else if (last_state?.tag === 'looking' && state.tag !== 'looking') {
      mi.set_disabled(false)
    }
  })

  const global_error_display = el('div', { class: 'global-error' })
  global_error_display.style.display = 'none'
  // True while the banner shows an error thrown by the Z3 engine's own script.
  let banner_shows_engine_error = false
  const show_error = (message: string, from_engine: boolean = false) => {
    banner_shows_engine_error = from_engine
    global_error_display.innerHTML = ''
    global_error_display.appendChild(el('div', { class: 'error' }, 'Unexpected Exception!'))
    global_error_display.appendChild(el('div', { class: 'error' }, 'Email a bug report to ', el('a', { href: 'mailto:adjorlolo.k@northeastern.edu' }, 'Koissi Adjorlolo'), ' with a description of what you were doing when this error message popped up along with a screenshot of this page.'))
    global_error_display.appendChild(el('div', { class:' error' }, 'You can still use the app, but things might not work as expected.'))
    global_error_display.appendChild(el('div', { class:' error' }, message))
    global_error_display.style.display = 'block'
  }

  const unknown_error_to_string = (error: unknown): string => {
    if (error instanceof Error) {
      return error.message
    } else if (typeof error === 'string') {
      return error
    } else {
      try {
        return JSON.stringify(error)
      } catch {
        return String(error)
      }
    }
  }

  window.onunhandledrejection = (event) => {
    show_error(unknown_error_to_string(event.reason))
  }

  window.onerror = (event, source, lineno, colno, error) => {
    let message: string
    if (typeof event === 'string') {
      message = event
    } else if (error instanceof Error) {
      message = error.message
    } else if (event instanceof Event && 'message' in event) {
      message = String((event as ErrorEvent).message)
    } else {
      // For resource load errors, provide a more helpful message
      if (source && source.includes('z3')) {
        message = 'Failed to load Z3 WebAssembly module. This may be due to iOS Safari limitations with large WebAssembly files. Try using a desktop browser.'
      } else {
        message = 'A resource failed to load'
      }
    }
    if (source) {
      message += ` (at ${source}:${lineno}:${colno})`
    }
    // When Z3 dies in one of its threads, its script also throws on this page,
    // which lands here. If the solver has reported that failure in the status
    // line (with what to do), this banner would only contradict it.
    const from_engine = typeof source === 'string' && source.includes('z3-built')
    if (from_engine && is_solver_failure(model_finder.state.get())) {
      return
    }
    show_error(message, from_engine)
  }

  // The same, when the engine's error reached the banner before the solver's
  // report reached the status line (the usual order).
  model_finder.state.watch((state) => {
    if (banner_shows_engine_error && is_solver_failure(state)) {
      banner_shows_engine_error = false
      global_error_display.style.display = 'none'
    }
  })

  return el('div', {},
    el('div', { class: 'header' },
      el('h1', { style: 'font-weight: bold; font-size: 1.5em; margin: 0;' }, 'PrSAT 3.1'),
      el('br', {}),
      el('div', {},
        'For more information regarding syntax, usage, etc., see the ',
        el('a', { href: 'https://fitelson.org/PrSAT/', target: '_blank' }, 'official PrSAT 3.1 webpage'),
        '.',
      ),
    ),
    global_error_display,
    mi.element,
    model_finder.element,
  )
}

if (!hasMathMLSupport()) {
  alert('No mathML support :(')
  throw new Error('No mathML support :(')
}

root.appendChild(main())

// Exact arithmetic for model display. The same rounding rules apply to
// rational numbers, quadratic surds and isolating intervals for other roots.
export const big_abs = (n: bigint): bigint => n < 0n ? -n : n

// Floor of the square root of a non-negative integer, by Newton's iteration
// in BigInt. The number of steps grows with the logarithm of the size of n.
// (A floating-point first guess corrected in steps of 1 took time
// proportional to the square root of n for large n, and failed outright
// above the range of a double.)
export const integer_sqrt = (n: bigint): bigint => {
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
export const rational_to_decimal_text = (n: bigint, d: bigint): string => {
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
export const negate_decimal_text = (text: string): string =>
  text.startsWith('-') ? text.slice(1) : /[1-9]/.test(text.split('e')[0]) ? `-${text}` : text

export const gcd = (a: bigint, b: bigint): bigint => {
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
export const quadratic_decimal_text = (constant: bigint, sqrt_coeff: bigint, radicand: bigint, denominator: bigint): string => {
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
export const simplifyQuadraticRoot = (a: bigint, b: bigint, c: bigint, index: number): SimplifiedQuadratic => {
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

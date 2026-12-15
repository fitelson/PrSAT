export const DEFAULT_DEBOUNCE_MS = 150
export const CONSTRAINT_INPUT_PLACEHOLDER = 'Enter constraint'
export const BATCH_CONSTRAINT_INPUT_PLACEHOLDER = 'Enter constraints separated by newlines'
export const EVALUATOR_INPUT_PLACEHOLDER = 'Enter expression'
export const BATCH_EVALUATOR_INPUT_PLACEHOLDER = 'Enter expressions separated by newlines'
export const INFO_MESSAGE_EMPTY = 'ⓘ How?'
export const INFO_MESSAGE_ERROR = 'ⓘ Error!'
export const INFO_MESSAGE_OKAY = 'ⓘ'
export const FIND_MODEL_BUTTON_LABEL = 'Find Model'
export const CANCEL_BUTTON_LABEL = 'Cancel'
export const DEFAULT_MULTI_INPUT_MODE: 'Batch' | 'Multi' = 'Multi'
export const CONSTRAINT_INPUT_INSTRUCTIONS = `
To insert a [Constraint], type in one of:
- '[RealExpr] = [RealExpr]' for equality,
- '[RealExpr] ≠ [RealExpr]' or '[RealExpr] != [RealExpr]' for disequality,
- '[RealExpr] < [RealExpr]' for less than,
- '[RealExpr] > [RealExpr]' for greater than,
- '[RealExpr] ≤ [RealExpr]' or '[RealExpr] <= [RealExpr]' for less than or equal to,
- '[RealExpr] ≥ [RealExpr]' or '[RealExpr] >= [RealExpr]' for greater than or equal to,
- '~[Constraint]' or '![Constraint]' for negation ('-' also negates, but only a parenthesized constraint, as in '-(Pr(A) = 1)'; '-Pr(A) = 1' is arithmetic),
- '[Constraint] ∨ [Constraint]', '[Constraint] \\/ [Constraint]', or '[Constraint] v [Constraint]' for disjunction,
- '[Constraint] & [Constraint]' or '[Constraint] /\\ [Constraint]' for conjunction,
- '[Constraint] → [Constraint]', '[Constraint] -> [Constraint]', or '[Constraint] > [Constraint]' for conditional,
- '[Constraint] ↔ [Constraint]', '[Constraint] <-> [Constraint]', or '[Constraint] <> [Constraint]' for biconditional.

To insert a [RealExpr], type in one of:
- Any number (integer or decimal),
- A lower-case word such as 'x' for a real variable (its value is shown with the model),
- 'Pr([Sentence])' for probability,
- 'Pr([Sentence] | [Sentence])' for conditional probability,
- '-[RealExpr]' for negatives,
- '[RealExpr] + [RealExpr]' for addition,
- '[RealExpr] - [RealExpr]' for subtraction,
- '[RealExpr] * [RealExpr]' for multiplication,
- '[RealExpr] / [RealExpr]' for division,
- '[RealExpr]^[IntegerLiteral]' for exponentiation (absolute exponent at most 1024; write a negative exponent in parentheses, as in 'x^(-2)', and it requires a nonzero base; x^0 is 1 for every defined x, including 0^0).

To insert a [Sentence], type in one of:
- '⊤' or 'true' for truth (hint: the ⊤ is read as 'top', not 'tee'),
- '⊥' or 'false' for falsity,
- Any upper-case letter for propositional variable, optionally followed by an integer > 0,
- '~[Sentence]', '![Sentence]', or '-[Sentence]' for negation,
- '[Sentence] ∨ [Sentence]', '[Sentence] \\/ [Sentence]', or '[Sentence] v [Sentence]' for disjunction,
- '[Sentence] & [Sentence]' or '[Sentence] /\\ [Sentence]' for conjunction,
- '[Sentence] → [Sentence]', '[Sentence] -> [Sentence]', or '[Sentence] > [Sentence]' for conditional,
- '[Sentence] ↔ [Sentence]', '[Sentence] <-> [Sentence]', or '[Sentence] <> [Sentence]' for biconditional.

Logical precedence (tightest to loosest) is negation, conjunction, disjunction, conditional, then biconditional. Parentheses override precedence.

Symbols: the only Unicode symbols accepted are the ones listed above (∨, →, ↔, ≠, ≤, ≥, ⊤, ⊥). Type '&' rather than ∧, '~' rather than ¬, and the keyboard '-', '*' and '/' rather than −, × and ÷.

Comparisons do not chain: 'Pr(A) > Pr(B) > Pr(C)' is a syntax error. Because '>' between constraints is the conditional, 'x > y > z > w' means '(x > y) → (z > w)'. Write a chain as a conjunction, as in 'x > y & y > z'.

Undefined terms: 'Pr(X | Y)' is undefined when Pr(Y) = 0, and so is any division by zero. A comparison containing an undefined term is false, and so is the negation of a constraint containing one. The other connectives combine these truth values in the usual way, so a conditional whose antecedent is such a comparison is true, and so is a biconditional of two such comparisons. Rewrites that add or remove '~' (such as 'X → Y' to '~X ∨ Y', contraposition, or dropping '~~') can therefore change the result when a term may be undefined.

Limits: at most 12 distinct sentence letters. Arithmetic may nest at most 256 levels, so one chain of +, -, * or / has at most 256 terms. A power may expand to at most 65536 terms: nested exponents multiply, and a probability in the base counts once for each truth-table row it covers, so with many sentence letters the largest usable exponent is smaller than 1024.
`.trim()
export const CONSTRAINT_OR_REAL_EXPR_INPUT_INSTRUCTIONS = `
You can either insert a Constraint or a Real Expression.

${CONSTRAINT_INPUT_INSTRUCTIONS}
`.trim()

export const SAT = 'Constraints are SATisfiable!'
export const UNSAT = 'Constraints are UNSATisfiable!'
export const UNKNOWN = 'Unable to determine if constraints are satisfiable'
export const unknown_after_timeout = (seconds: number): string =>
  `${UNKNOWN}: the solver reached the ${seconds}-second time limit. Raise the Timeout to let it search longer.`
export const CANCELLED = 'Solve was cancelled'
export const SEARCH = 'Searching for model satisfying constraints...'
export const CANCELLING = 'Cancelling...'

export const DIV0 = 'Division by zero!'
export const UNDEFINED_TERM_NOTE = '(a term is undefined in this model: zero denominator)'
export const NO_MODEL = 'No model to evaluate!'

export const CANCEL_OVERRIDE_TIMEOUT_MS = 5 * 1000
export const DEFAULT_SOLVE_TIMEOUT_MS = 1 * 1000 * 60

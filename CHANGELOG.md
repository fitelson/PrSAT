# TwistPrSAT changelog

## 2026-12-01 — December 2026 code-review fixes

These are the fixes from the December 2026 review of classical PrSAT 3.0,
brought to TwistPrSAT. The `LET_K+` semantics, the probability translation and
the certificates in `src/letk.spec.ts` are unchanged.

- Solver: one Z3 context is now shared by every solve. A context per solve was
  never freed and exhausted Z3's 2 GB heap after roughly two hundred solves in
  one page session. The `LET_K+` solve path (`letk_sat_wrapped`) uses the
  shared context.
- Solver: a cancel now loads exactly one fresh Z3 instance and stops the old
  instance's worker threads. If Z3 itself aborts (out of memory), a fresh
  instance is loaded automatically.
- Solver: constraint-level biconditionals are guarded without copying both
  sides, so long `<->` chains no longer double the solver input per link. A
  power is rejected once it would expand past 65,536 terms; because a `LET_K+`
  probability can be a sum of several hundred states, this limit is reached at
  smaller exponents than in classical PrSAT.
- Solver: reaching the time limit is reported as such, with the limit, in place
  of the bare "Unable to determine" message.
- Language: real variables must be lower-case words. An upper-case letter
  outside `Pr(...)` (as in `Pr(A) > B`) is now a syntax error; it used to be
  read silently as a free real variable. The connective words `o`, `cnot` and
  `v` are unaffected inside `Pr(...)`, and every published example file parses
  as before.
- Language: variable names are prefixed with `v_` in the solver input, so
  `and`, `or` and `true` cannot collide with SMT-LIB builtins.
- Language: exponents that are not integer literals (`x^2^3`, `x^(1/2)`) are
  rejected when typed, not at solve time. Extremely long or deeply nested lines
  are a syntax error; they used to overflow the stack.
- Model: values of real variables are shown with the model, including for
  constraints with no sentence letters, and the evaluator is available for
  those models.
- Model: displayed values are exact. Large integers and rationals keep all
  their digits, and quadratic irrationals are simplified in exact integer
  arithmetic.
- Model: evaluating a variable Z3 left unassigned (for example after `0*x = 0`)
  no longer throws, and the `LET_K+` evaluator marks a constraint result that
  depends on an undefined term (a zero denominator).
- Interface: Find Model is enabled only when Z3 is loaded, no search is
  running, and every row parses. A failed solve clears the previous model. A
  finished result is no longer replaced when Z3 finishes reloading.
- Interface: Backspace at the start of the first row no longer appends its text
  to the second row. Load From File clears the batch buffer. Text being typed
  into an Evaluate box is no longer erased when a solve finishes, and a row's
  preview dims while typing instead of vanishing.
- Interface: debug logging of every model and state change was removed.
- Documentation: the help text describes real variables, undefined terms,
  negative exponents, and the `-` negation caveat. The quick-start guide
  describes real variables and undefined terms.
- Tests: added `src/wrapped_solver.spec.ts` for the `LET_K+` solve path, parser
  and example-file tests for the lower-case variable rule, and ten Chromium
  regressions in `tests/simple.spec.ts`.
- Checks: build, lint, 655 unit tests and 32 Chromium tests pass, and the 16 family contracts pass locally under the `twistprsat` profile. Every LET_K+ certificate is unchanged and passes.

## 2026-12-01 — Toolchain refresh

- Refreshed the build and test toolchain to the PrSAT family versions: Vite 8.4.0,
  Vitest 5.1.2, Playwright 1.65.1, ESLint 10.16.0, typescript-eslint 8.74.0,
  jsdom 31.0.1 and @types/node 26.6.11, with compatible transitive dev-dependency
  updates; npm pin 12.2.3.
- Moved to the family TypeScript setup: native compiler 7.0.2 for builds, with
  the TypeScript 6.0.3 API for typed lint. Two type-only source edits were
  needed: an explicit `Res<number, EvaluationError>` return type on the division
  evaluator callback.
- Runtime dependencies are unchanged (z3-solver 5.4.1, engine 5.4.1.0).
- Checks: build, lint, 608 unit tests and 22 Chromium tests pass; the built
  package passes the engine/SAT/UNSAT browser probe; npm audit reports zero
  vulnerabilities.

## 2026-08-27 — Twist-only public release

- Implemented exact six-valued `LET_K+` semantics and base-six truth tables.
- Added reliability `○`/`o`; classical negation `∼`/`cnot` expands to
  implication to falsity.
- Added the production-style Z3 decision path for positive-extension
  probability.
- Added exhaustive connective-table tests and executable certificates for the
  paper's probability propositions, representation translations, Example 1,
  and 36-cell two-formula partition.
- Removed all Classical and three-valued semantic selectors and runtime paths;
  the application now exposes only `LET_K+` twist semantics.
- Expanded the public header with a detailed quick-start guide, syntax,
  coordinate and region formulas, solver guidance, definedness conditions,
  and the four-letter resource bound.
- Added a downloadable, ready-to-load example file for the uniform six-region
  model, verified by Z3.
- Expanded the theorem pack to eleven UNSAT challenges and three SAT
  countermodels, including the gap-glut balance identity and models witnessing
  conflict, uncertainty, and De Morgan noncomplementarity.
- Added `TwistPrSAT_all_examples.txt`, a single labeled master file containing
  the uniform six-region model and every SAT and UNSAT example so far.
- Removed Random Search, its worker, browser equation solver, Maple bridge,
  numerical optimizer, rational reconstruction, and their tests. TwistPrSAT is
  now Z3-only, matching production PrSAT's solver surface.
- Deployed to `https://fitelson.org/PrSAT/twist/`.

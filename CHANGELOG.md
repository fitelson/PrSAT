# PrSAT 3.1 (Experimental) Changelog

## 2026-12-01

- Refreshed the build and test toolchain: Vite 8.4.0, Vitest 5.1.2,
  Playwright 1.65.1, ESLint 10.16.0, typescript-eslint 8.74.0, jsdom 31.0.1,
  and @types/node 26.6.11, with compatible transitive dev-dependency updates.
  The npm pin is now 12.2.3. TypeScript native 7.0.2 is unchanged.
- Corrected the TypeScript 6.0.3 compatibility-API alias to
  `npm:typescript@6.0.3`, which the lockfile already installed; the old
  `@typescript/typescript6@6.0.3` spec does not exist on npm.
- Runtime dependencies are unchanged (z3-solver 5.4.1, engine 5.4.1.0).
- Clean release checks: build, lint, 622 unit tests, 23 Chromium tests and
  8 family contracts pass; a built-package browser probe covering ERS and CCK
  passes; npm audit reports zero vulnerabilities.

### Fixed: December 2026 code review

These are the fixes made to classical PrSAT 3.0 after its December 2026 code review, applied to all three semantic modes (Classical, Trivalent (ERS) and Trivalent (CCK)). The ERS and CCK semantics are unchanged.

Solver and Z3 lifetime
- One Z3 context is now shared by every solve in every mode. A context per solve was never freed and exhausted Z3's 2 GB heap after about 186 solves in one page session.
- A cancel now loads exactly one fresh Z3 instance and stops the old instance's worker threads, so cancelled solves no longer leak a whole Z3 instance. If Z3 itself aborts (out of memory), a fresh instance is loaded automatically.
- Constraint-level biconditionals are guarded without copying both sides; long `<->` chains no longer double the solver input per link. Nested powers are rejected once they would expand past 65,536 terms; in the trivalent modes the count includes all three parts of a totalized probability.
- Reaching the time limit is reported as such, with the limit, in place of the bare "Unable to determine" message.

Language
- Real variables must be lower-case words. An upper-case letter outside `Pr(...)` (as in `Pr(A) > B`) is now a syntax error; it used to be read silently as a free real variable.
- Variable names can no longer collide with SMT-LIB builtins (`and`, `or`, `true`); they are prefixed with `v_` in the solver input.
- Exponents that are not integer literals (`x^2^3`, `x^(1/2)`) are rejected when typed, not at solve time.
- Extremely long or deeply nested lines are a syntax error; they used to overflow the stack and show the "Unexpected Exception" banner.

Model display and evaluation
- Values of real variables are shown with the model in every mode, including for constraints with no sentence letters, and the evaluator is available for those models.
- Displayed values are exact. Large integers and rationals keep all their digits, and quadratic irrationals are simplified in exact integer arithmetic; both used to pass through floating point.
- Evaluating a variable Z3 left unassigned (for example after `0*x = 0`) no longer throws, in any mode.
- The evaluator marks a constraint result that depends on an undefined term (a zero denominator). In the trivalent modes a probability whose true-plus-false mass is zero still has the value 1 and is not marked; only a division or negative power written in the input can be undefined there.

Interface
- Find Model is enabled only when Z3 is loaded, no search is running, and every row parses. Ticking Regular or a trivalent mode with an empty or invalid input does not enable it.
- A failed solve clears the previous model; it no longer stays on screen under the error.
- A finished result (such as "Solve was cancelled") is no longer replaced when Z3 finishes reloading.
- Backspace at the start of the first row no longer appends its text to the second row.
- Load From File clears the batch buffer, so a later Parse click cannot overwrite edits with the file's contents.
- Text being typed into an Evaluate box is no longer erased when a solve finishes, and a row's preview dims while typing instead of vanishing.
- Debug logging of every model and state change was removed.

Documentation and tests
- The help text and project webpage now document real variables, undefined terms in each mode, negative exponents, and the `-` negation caveat.
- Added `src/wrapped_solver.spec.ts` for the solve path the app uses, covering the classical, ERS and CCK paths, plus Chromium regressions for all three modes.
- Checks: build, lint, 665 unit tests, 41 Chromium tests and 16 family contracts pass. An independent exact cross-check of 2,500 random classical problems found no disagreement.

## 2026-10-13

- Aligned the build and test toolchain with classical PrSAT: TypeScript native
  compiler 7.0.2 plus the TypeScript 6.0.3 compatibility API, Vite 8.3.4,
  Vitest 5.0.4, Playwright 1.64.0, ESLint 10.12.0, typescript-eslint 8.71.2,
  and jsdom 30.1.2. Recorded the Node/npm compatibility requirements.
- Added an explicit numeric evaluator return type for TypeScript 7 inference.
  The existing Z3 5.2.0 wrapper and Z3 5.1.0.0 engine are retained.
- Clean release checks: build, lint, 622 unit tests and 23 Chromium tests pass;
  npm audit reports zero vulnerabilities.

## 2026-07-10

### Fixed: solver soundness and trivalent evaluation

- Invalidated parsed constraints immediately when a debounced edit begins, preventing Classical, ERS, and CCK searches from using stale visible input.
- Required nonzero bases for negative powers and capped absolute integer exponents at 1024.
- Made model evaluation use the solver's branch-local division-definedness semantics in all three modes.
- Made ERS and CCK evaluators recognize real variables declared by the solved constraint set.
- Started cancellation deadlines at the abort request and bounded background Z3 reinitialization.
- Added conventional logical precedence: negation, conjunction, disjunction, conditional, then biconditional.

### Changed: resource budgets, browser gate, and caching

- Added a shared 4,096-state budget: at most 12 sentence letters in Classical/ERS and 7 in CCK (2,187 three-valued rows).
- Moved truth-table construction into the search error boundary so oversized inputs fail cleanly instead of freezing or producing an unhandled rejection.
- Upgraded the development toolchain and made Playwright Chromium-only and serial; re-enabled the previously skipped cancellation scenarios.
- Added browser coverage for stale edits, CCK solving/model rows, and CCK resource-limit errors, plus unit regressions for all repaired solver/evaluator paths.
- Restricted immutable caching to content-hashed Vite assets; stable Z3 and service-worker files now revalidate, and Z3 runtime URLs carry the solver version to bypass stale hosting-cache entries.
- Documented exponent, precedence, and semantic-mode resource limits and corrected negative-base MathML grouping.
- Verification: `npm run lint`, `npm run build`, and `npm test` pass (622 unit tests and all 23 Chromium tests). `npm audit` reports 0 vulnerabilities.

## 2026-06-24

### Changed: public-facing Z3 decision-procedure branch

- Retitled the package as `prsat-3.1-z3`.
- Removed the alternate solver UI and kept Z3 as the only decision procedure.
- Kept all three semantic modes: Classical, Trivalent (ERS), and Trivalent (CCK).
- Removed local-only solver service scripts and implementation files that are not part of the public Z3 app.
- Deployed the public build to `https://fitelson.org/PrSAT/trivalent/`.
- Retitled the visible interface as `PrSAT 3.1 (Experimental)` and removed the visible `Decision procedure: Z3` label.
- Added a single-paragraph public header note with links to the PrSAT project page and Branden Fitelson.

### Added: Cantwell-Cooper-Kleene trivalent mode

- Added `Trivalent (CCK)` as a second trivalent semantic mode.
- The user-facing language still has one conditional token, `->`; ERS and CCK are mutually exclusive semantic selections.
- CCK uses `3^n` atomic rows with `T/N/F` values, strong Kleene `~`, `&`, and `v`, Cooper `->`, and Cantwell probability over true-plus-false rows.
- Pure CCK translation lives in `src/cck.ts`; the Z3 wrapper lives in `src/cck_sat.ts`.
- Model tables display CCK atomic rows with `T`, `N`, and `F`; ERS/classical tables remain bivalent.
- In both trivalent modes, conditional probabilities `Pr(B | A)` are translated as probabilities of the corresponding conditionals `Pr(A -> B)` under the selected theory's rules.

## 2026-06-23

### Added: Pr3SAT / ERS trivalent probability mode

- Added a Cooper-style trivalent probability mode selected by `Trivalent (ERS)`.
- New semantic core in `src/cooper.ts` computes probability of `A` as true mass over true-plus-false mass.
- Z3 wrapper in `src/pr3_sat.ts`.
- In classical mode, `->` is material implication; in trivalent mode, `->` has Cooper semantics.
- Conditional probability `Pr(B | A)` is translated as `Pr(A -> B)` under the selected trivalent semantics.
- The model evaluator uses the selected semantics.

## 2026-06-12

### Added: Decimals toggle in Evaluate model

- Added a `Decimals` / `Fractions` toggle in the Evaluate model toolbar.
- Exact model values can be displayed as 4-decimal approximations without changing the underlying model.

## 2026-06-10

### Fixed: Z3 and UI bug-fix pass

- Fixed SMT-LIB soundness bugs for nested conditionals, subtraction, division, integer exponentiation, exact literals, parser backtracking, and conditional-probability denominator guards.
- Fixed runtime/UI issues around free real variables, native Z3 timeouts, model extraction/formatting, cancellation, batch/file/clipboard behavior, and table-image export.
- Hid the internal one-state probability table for arithmetic-only constraints.

## Earlier 3.0 Work

- Upgraded `z3-solver` to 4.16.0 and refreshed bundled WASM assets.
- Documented two-level connective overloading on the project webpage.
- Added save/export controls for translated constraints, SMT-LIB input, and model tables.
- Improved Z3 model display for rationals and algebraic numbers.

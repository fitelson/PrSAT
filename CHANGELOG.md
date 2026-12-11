# PrSAT 3.1 Changelog

> **Note:** This is a local build for deployment to fitelson.org.

## PrSAT 3.1 (2026-12-10)

> Discovered and implemented with **Gemini 4 Neon**.

### Exact structural reductions & solver optimizations (`src/solver_inputs.ts`, `src/z3_integration.ts`)
- **Junction-tree (chordal clique) decomposition:** Partitions sentence letters via min-fill triangulation of their co-occurrence graph across `Pr(...)` / `Pr(... | ...)` terms and solves over the smaller marginal cliques with separator consistency equations. Multi-pair confirmation comparisons (64–256 states) and conditional chains drop to 8–28 variables and solve in milliseconds.
- **Coarsest distinguishing partition:** Merges truth-table states within each clique that agree on every event and separator letter in the query, splitting bucket probabilities evenly when lifting back to all $2^N$ states (preserving Regularity $a_i > 0$).
- **Top-level zero-state propagation & sound constant folding:** Extracts forced zero states from top-level conjuncts (`Pr(E) = 0`, `Pr(E) = 1`, `Pr(A | B) = 0`, `Pr(A | B) = 1`), returns instant UNSAT if a forced-zero bucket is known positive (e.g. under Regular), and folds `0/d` and `d/d` only when `d` is proven strictly positive.
- **Linear fast path (`QF_LRA`):** Routes syntactically linear cleared constraint sets directly to Z3's exact linear simplex solver with the full time budget.
- **Projective scaling:** On homogeneous single-clique problems with a known-positive state (plus a generalized projective variant for conditional-heavy Regular problems), fixes one positive state to `1` and normalizes after SAT.
- **Upgraded Z3 5.5.0 portfolio & exact model lifting:** Adds preprocessed `AndThen('simplify', 'propagate-values', 'solve-eqs', With('qfnra-nlsat', ...))` tactics (cached per context) and sound one-sided Regularity monotonicity shortcuts (under Regular, non-regular is accepted only on UNSAT; under non-Regular, regular is accepted only on SAT). Lifted models support exact `BigInt` rationals, exact algebraic `root-obj` irrationals, free real variables, and cross-clique model evaluation.
- **Benchmarks (Z3 5.5.0 WASM):** 102-case `probability_table_generator_inputs.txt` suite drops from 25.1 s to 8.75 s (max 1.29 s); 60-case held-out suite drops from 5.03 s to 0.99 s across the 58 solvable cases; a 25-problem hard challenge suite jumps from 17/25 (135.8 s) to 23/25 (5.76 s across all 23 solvable problems), with 0 verdict disagreements across all 187 cases plus a 200-problem randomized soundness cross-check.

### Faster page loading (`vite.config.ts`, `public/.htaccess`, `src/z3_integration.ts`)
- Content-hashed Z3 engine URLs (`z3-built.js?v=<hash>` and `z3-built.wasm?v=<hash>`) with Apache `DEFLATE` compression on `application/wasm` (~39 MB $\to$ ~9 MB on first visit) and 1-year immutable caching (0 MB on repeat visits).

### Version & webpage update
- Bumped the public classical app and webpage (`webpage/index.html`) from PrSAT 3.0 to **PrSAT 3.1**, with a new "What's New in PrSAT 3.1" section explaining the optimizations.

## 2026-12-05 (PrSAT 3.0 solver portfolio)

- Before the usual solver input, a solve now tries a few exact
  reformulations for a short time each (`src/solver_inputs.ts`): the
  probabilities that occur in the problem as the unknowns, the same with every
  comparison cleared of fractions, and the usual input with another Z3
  variable order. The first SAT or UNSAT answer is used; otherwise the usual
  input gets the rest of the time limit.
- Measured through the page's solve path with the 60-second limit: on the 102
  cases of `probability_table_generator_inputs.txt` (each problem with and
  without Regular), 102 answered instead of 96, total time 25 s instead of
  650 s; on 60 further cases from the other example files and the test suites,
  58 instead of 56, 125 s instead of 343 s. No case answered before was lost,
  no verdict changed, and every model was checked against the constraints. The
  four-way independence problem takes about 0.2 s.
- Trade-off: the short attempts use up to 15% of the time limit (9 s of the
  default 60 s), and the usual input gets the rest. A problem that only the
  usual input can answer, and only in the last 15% of the limit, now reaches
  the limit. Problems the usual input answers almost at once can take up to
  about 2 s longer, while the attempts run first.
- Translated constraints, "Save translated constraints" and "Save SMTLIB input"
  are unchanged: they show and save the usual input, also when another input
  gave the answer.

## 2026-12-01

- Refreshed the build and test toolchain: Vite 8.4.0, Vitest 5.1.2,
  Playwright 1.65.1, ESLint 10.16.0, typescript-eslint 8.74.0, jsdom 31.0.1,
  and @types/node 26.6.11, with compatible transitive dev-dependency updates.
  The npm pin is now 12.2.3. TypeScript native 7.0.2 is unchanged.
- Corrected the TypeScript 6.0.3 compatibility-API alias to
  `npm:typescript@6.0.3`, which the lockfile already installed; the old
  `@typescript/typescript6@6.0.3` spec does not exist on npm.
- Runtime dependencies are unchanged (z3-solver 5.4.1, engine 5.4.1.0).
- Clean release checks: build, lint, 594 unit tests, 19 Chromium tests and
  8 family contracts pass; a built-package browser probe passes; npm audit
  reports zero vulnerabilities.

### Fixed: December 2026 code review

Solver and Z3 lifetime
- One Z3 context is now shared by every solve. A context per solve was never freed and exhausted Z3's 2 GB heap after about 186 solves in one page session.
- A cancel now loads exactly one fresh Z3 instance and stops the old instance's worker threads, so cancelled solves no longer leak a whole Z3 instance. If Z3 itself aborts (out of memory), a fresh instance is loaded automatically.
- Constraint-level biconditionals are guarded without copying both sides; long `<->` chains no longer double the solver input per link. Nested powers are rejected once they would expand past 65,536 terms.
- Reaching the time limit is reported as such, with the limit, in place of the bare "Unable to determine" message.

Language
- Real variables must be lower-case words. An upper-case letter outside `Pr(...)` (as in `Pr(A) > B`) is now a syntax error; it used to be read silently as a free real variable.
- Variable names can no longer collide with SMT-LIB builtins (`and`, `or`, `true`); they are prefixed with `v_` in the solver input.
- Exponents that are not integer literals (`x^2^3`, `x^(1/2)`) are rejected when typed, not at solve time.
- Extremely long or deeply nested lines are a syntax error; they used to overflow the stack and show the "Unexpected Exception" banner.

Model display and evaluation
- Values of real variables are shown with the model, including for constraints with no sentence letters, and the evaluator is available for those models.
- Displayed values are exact. Large integers and rationals keep all their digits, and quadratic irrationals are simplified in exact integer arithmetic; both used to pass through floating point.
- Evaluating a variable Z3 left unassigned (for example after `0*x = 0`) no longer throws.
- The evaluator marks a constraint result that depends on an undefined term (a zero denominator).

Interface
- Find Model is enabled only when Z3 is loaded, no search is running, and every row parses. Ticking Regular with an empty or invalid input no longer enables it.
- A failed solve clears the previous model; it no longer stays on screen under the error.
- A finished result (such as "Solve was cancelled") is no longer replaced when Z3 finishes reloading.
- Backspace at the start of the first row no longer appends its text to the second row.
- Load From File clears the batch buffer, so a later Parse click cannot overwrite edits with the file's contents.
- Text being typed into an Evaluate box is no longer erased when a solve finishes, and a row's preview dims while typing instead of vanishing.
- Debug logging of every model and state change was removed.

Documentation and tests
- The help text and project webpage now document real variables, undefined terms, negative exponents, and the `-` negation caveat.
- Added `src/wrapped_solver.spec.ts` for the solve path the app uses, plus eight Chromium regressions. Two timing-sensitive assertions were made robust.
- Checks: build, lint, 620 unit tests, 27 Chromium tests and 8 family contracts pass. An independent exact cross-check of 2,500 random problems found no disagreement before or after these changes.

## 2026-10-13

- Updated Vitest to 5.0.4 and typescript-eslint to 8.71.2, with compatible
  transitive dependency updates. The existing Z3 5.2.0 wrapper and Z3 5.1.0.0
  engine are retained.
- Clean release checks: build, lint, 594 unit tests and 19 Chromium tests pass;
  npm audit reports zero vulnerabilities.

## 2026-10-11

### Upgraded: Runtime, Build, Test, and Solver Tooling

- Upgraded Node.js to 26.11.1 and npm to 12.2.0, and recorded their compatibility contract in `package.json`.
- Upgraded every direct dependency to its latest stable release, including `z3-solver` 5.2.0, Playwright 1.64.0, jsdom 30.1.2, ESLint 10.12.0, Vite 8.3.4, and Vitest 5.0.3.
- Adopted TypeScript 7.0.2 for compilation, with the official TypeScript 6.0.3 compatibility API package used side-by-side by `typescript-eslint` until it supports the TypeScript 7 API.
- Verified that the bundled and live-deployed Z3 JS/WASM files are byte-identical to `z3-solver` 5.2.0; the embedded native engine reports Z3 5.1.0.0, matching the latest stable upstream Z3 release.
- Verification: `npm run build`, `npm run lint`, and `npm test` pass (594 committed unit tests and all 19 Chromium tests). `npm audit` reports 0 vulnerabilities.

## 2026-08-31

### Changed: Project Webpage Branding

- Added `(*a.k.a.*, The Probability Table Generator)` beneath the PrSAT 3.0 project-page subtitle, with responsive desktop/mobile styling.
- Deployed the updated project webpage to `https://fitelson.org/PrSAT/`.

## 2026-07-10

### Fixed: Solver Soundness, Input Races, and Evaluation

- Invalidated parsed constraints as soon as a debounced textbox edit begins, so Find Model can never solve a stale constraint set that no longer matches the visible input.
- Added the missing nonzero-base guard for negative integer powers, including powers nested inside probabilistic constraints.
- Evaluated division-by-zero guards in their local Boolean context, keeping solver and model-evaluator results consistent under disjunction and the other logical connectives.
- Started the cancellation deadline at the abort request rather than after cancellation cleanup, with bounded fallback and deduplicated solver reinitialization.
- Gave conjunction, disjunction, conditional, and biconditional their conventional precedence while preserving right associativity within each level.
- Added explicit limits of 12 sentence letters per truth table and absolute integer exponents of 1024 to prevent accidental exponential or linear resource exhaustion.
- Parenthesized negative power bases in MathML output and documented power/precedence behavior in both help surfaces.

### Changed: Chromium Test Gate and Production Caching

- Upgraded Playwright and the development toolchain, removed Firefox/WebKit projects, and made the browser suite Chromium-only and serial.
- Included browser tests and configuration files in TypeScript and ESLint checks; fixed a missing `await` and other async test hygiene issues.
- Added end-to-end coverage for stale debounced input plus unit regressions for negative powers, local division-by-zero guards, precedence, cancellation timing, and resource limits.
- Restricted immutable caching to Vite's content-hashed assets; stable Z3 and service-worker filenames now revalidate.
- Re-enabled the three previously skipped cancellation scenarios after making them bounded and reliable.
- Verification: `npm run lint`, `npm run build`, and `npm test` pass (600 unit tests and all 19 Chromium tests). `npm audit` reports 0 vulnerabilities.

## 2026-06-12

### Added: Decimals toggle in Evaluate model

New "Decimals" button to the right of Clear in the Evaluate model toolbar (ported from the 3.1 experimental fork). Toggles all evaluation results between exact values and 4-decimal-place approximations (e.g. 111/88 vs 1.2614); the button relabels to "Fractions" while decimals are shown. Quadratic-root values show their decimal approximation; higher-degree roots keep their exact display. Implemented via a `show_decimals` editable in `model_evaluators` (`src/text_to_display.ts`) and a new optional `extra_toolbar_buttons` parameter on `generic_input_block` (`src/block_playground.ts`). Verification: `npm run build` passes; `npx vitest --run` passes (585 tests, 1 skipped). Committed (3ff62b6), pushed, and deployed to fitelson.org on 2026-06-12.

## 2026-06-10

### Fixed: Soundness and Runtime Bugs from June 2026 Review

- Fixed SMT-LIB emission for nested constraint-level conditionals so `=>` stays binary instead of being flattened into an invalid n-ary/right-association shape.
- Fixed nested subtraction and division emission so right operands are preserved instead of being flattened into left-associative n-ary arithmetic.
- Reworked exponentiation support: integer literal powers are expanded to multiplication/division before reaching Z3, while unsupported non-integer exponents fail with a clear error.
- Fixed parser backtracking for chained sentence/constraint connectives by replacing repeated alternatives with right-associative chain parsing.
- Preserved exact numeric literal source text for large/precise literals so SMT-LIB output no longer silently rounds values or emits JS scientific notation.
- Scoped conditional-probability denominator guards to their logical context instead of globally hoisting `Pr(Y) != 0` assertions under disjunction/conditional/biconditional contexts.
- Declared and evaluated free real variables in solver/evaluator paths, and skipped non-state real declarations during probability-table model extraction.
- Added Z3 native timeout support to the live wrapped solver path.

### Fixed: UI, Input, Display, and Data-Structure Bugs

- Fixed timeout clearing, stale exception/status display, repeated cancel clicks, disabled solve options during active solves, empty-constraint Find Model enablement, save-table-image padding restoration, and global unhandled-rejection messages.
- Fixed batch/file input synchronization, repeated load of the same file, clipboard error handling, stale async display output after edits/removals, focused-row removal, and redundant focus churn.
- Hid the degenerate one-state `a_i` table, model evaluator pane, and save-table-as-image control for arithmetic-only constraints with no sentence letters.
- Fixed rational model stringification, root polynomial exponent/trailing-zero handling, displayed polynomial signs, exact S-expression matching, abortable sleep cleanup, `EditableDLL.watch_remove`, duplicate-data `DLL.insert_before`, and bounded random floats.

### Changed: Build, Deploy, and Documentation

- `npm run build` now refreshes bundled Z3 WASM/JS assets before TypeScript/Vite build.
- `npm run deploy` now uploads `dist/.` so dotfiles such as `.htaccess` are included.
- Production `.htaccess` now caches JS/CSS/WASM assets aggressively while keeping HTML fresh.
- Updated README clone URL, in-app help text, project webpage syntax/results text, and removed the stale Vite favicon link.
- Added regression tests for the critical SMT-LIB soundness failures, parser/numeric-literal fixes, model parsing/display helpers, S-expression matching, and input focus behavior.
- Verification: `npm run build` passes; `npx vitest --run` passes with 585 tests passing and 1 skipped.

## 2026-04-18 (later)

### Upgraded: z3-solver 4.15.4 → 4.16.0

- Bumped `z3-solver` to the latest upstream release. Rebuilt bundled WASM assets. All 567 unit tests pass.

**Changes:**
- `package.json`, `package-lock.json`: `z3-solver` 4.15.4 → 4.16.0
- `public/z3-built.js`, `public/z3-built.wasm`: refreshed via `npm run copy-files`

## 2026-04-18

### Documented: Logical Combinations of Probabilistic Constraints

- Documented on the project webpage that the same logical connectives (`~`, `&`, `v`/`\/`/`∨`, `->`/`>`/`→`, `<->`/`<>`/`↔`) work at two levels: sentence-level (inside `Pr(...)`, joining statements of propositional calculus) and constraint-level (joining whole probabilistic constraints). Added a side-by-side comparison table.
- Fixed two typos in the in-app input instructions where the conditional connective (`->`/`→`/`>`) was mislabeled as "biconditional" in both the Constraint and Sentence sections.

**Changes:**
- `webpage/index.html`: New "Logical Combinations of Probabilistic Constraints" subsection under Syntax & Usage
- `src/constants.ts`: Corrected "biconditional" → "conditional" for the `->`/`→`/`>` rules in `CONSTRAINT_INPUT_INSTRUCTIONS`
- `src/compound_constraint_demo.spec.ts`: Added regression test that parses a compound constraint built from `&` and `<->` and verifies it via Z3

## 2026-02-28

### Added: Contributors Section to README

- Added Contributors section listing Koissi Adjorlolo, Claude, and Branden Fitelson
- Re-authored initial commit to Koissi Adjorlolo so he appears in GitHub's Contributors sidebar

**Changes:**
- `README.md`: Added Contributors section at top of file

### Changed: Source Code Link on Webpage

- Updated the source code link on the project webpage from `github.com/imapersonman/PrSAT` to `github.com/fitelson/PrSAT`

**Changes:**
- `webpage/index.html`: Updated GitHub URL in the Source Code section

## 2026-02-16

### Changed: "No model to display" Punctuation

- Changed "No model to display!" to "No model to display." (period instead of exclamation mark)

**Changes:**
- `src/text_to_display.ts`: Updated message text in `model_finder_display`

### Added: Deploy Script

- Added `npm run deploy` script that builds and uploads `dist/` to fitelson.org via `scp`

**Changes:**
- `package.json`: Added `deploy` script

### Fixed: Dev Server Command in README

- Fixed the "Running the development server" section: changed `npm install` to `npm run dev`

**Changes:**
- `README.md`: Corrected the command in the dev server instructions

## 2026-02-13

### Removed: GitHub Actions CI Workflows

- Removed Playwright and static deployment CI workflows (not needed — tests are run locally)

**Changes:**
- `.github/workflows/playwright.yml`: Deleted
- `.github/workflows/static.yml`: Deleted

## 2026-02-11

### Removed: Redundant Clear Button from Model Evaluate Dialog

- Removed the Clear button that appeared next to the "Evaluate model" heading
- The block's own Clear button (in the Load/Save/Clear/Batch toolbar) remains

**Changes:**
- `src/text_to_display.ts`: Removed `clear_all` function and inline Clear button from model evaluators section

## 2026-02-03

### Added: "v" as Disjunction Symbol

- The parser now accepts lowercase `v` as a disjunction symbol in addition to `∨` and `\/`
- Users can now write `A v B` instead of `A \/ B` or `A ∨ B`

**Changes:**
- `src/pr_sat.ts`: Added `'v'` to `possible_constraint_connectives.disjunction` and `possible_sentence_connectives.disjunction`
- `src/constants.ts`: Updated instruction text to include `v` option and removed "(hint: the '∨' is NOT a v)" notes

### Simplified: Syntax Error Message

- Simplified syntax error display for invalid constraint entries
- Previously showed "ⓘ Error!" button with detailed parser error in popup
- Now shows "Syntax error (not a wff)." directly on the button
- Instructions popup still available when clicked

**Changes:**
- `src/block_playground.ts`: Changed error state button text from `INFO_MESSAGE_ERROR` to `"Syntax error (not a wff)."`; removed error message appended to popup

## 2026-01-31

### Added: Clear Button for Constraint Entry

- Added "Clear" button to the main constraint entry area, positioned to the right of "Show Batch Input"
- Clicking it resets all constraints to a single empty input box

**Changes:**
- `src/block_playground.ts`: Added `clear_button` in `generic_input_block()` that calls `block.set_fields([''])`

## 2026-01-29

### Improved: Simplified Quadratic Irrational Display

- Quadratic irrationals are now displayed in simplified form with decimal approximation
- Previously showed verbose unsimplified quadratic formula: `(-6 + √(6² - 4*8*(-1))) / (2*8)`
- Now shows simplified exact form plus decimal: `(-3 + √17) / 8 ≈ 0.1404`

**Simplifications applied:**
- Computes discriminant `b² - 4ac`
- Extracts perfect square factors from the radical (e.g., `√68 = 2√17`)
- Reduces fraction by GCD of numerator terms and denominator
- Appends 4-decimal approximation

**Special cases:**
- Perfect square discriminant: displays as rational number (no radical)
- Denominator of 1: omits fraction bar
- Zero constant term: shows just the radical term

**Changes:**
- `src/text_to_display.ts`: Added `gcd`, `gcd3`, `extractPerfectSquare`, `simplifyQuadraticRoot` helper functions; rewrote `quad_root_to_display` to use simplified form

## 2026-01-28

### Fixed: False "Division by zero!" in Model Evaluator

- Division-by-zero check now correctly handles the eliminated state variable
- Previously, `Pr(X | ~Y)` would incorrectly show "Division by zero!" even when `Pr(~Y) > 0`, because the eliminated state variable (e.g., `a_4`) was not substituted before evaluation — Z3's model completion assigned it 0

**Example:** With a model where `a_2 = 0` and `a_4 = 1/2`, evaluating `Pr(X | ~Y)` no longer falsely reports division by zero (`Pr(~Y) = a_2 + a_4 = 1/2`)

**Changes:**
- `src/z3_integration.ts`: Div-by-zero constraints now go through `eliminate_state_variable_index_in_constraint_or_real_expr()` before evaluation, matching what was already done for the main expression

### Fixed: Conditional Probability Division by Zero

- Model evaluator now correctly shows "Division by zero!" for conditional probabilities when the condition has probability zero
- Previously, `Pr(A | B)` would incorrectly evaluate to `0` when `Pr(B) = 0`; now it correctly reports undefined (0/0)

**Example:** With a model where `Pr(~Q) = 0`, evaluating `Pr(P | ~Q)` now shows "Division by zero!" instead of `0`

**Changes:**
- `src/pr_sat.ts`: `div0_conditions_in_real_expr()` now generates a div-by-zero check for `given_probability` expressions
- `src/z3_integration.ts`:
  - Fixed `real_expr_to_arith()` to construct state variable sums symbolically (was incorrectly evaluating the first variable)
  - Added `model_completion` parameter to `model.eval()` to correctly evaluate eliminated state variables in div-by-zero checks

### Updated: Video Demo Link

- Changed video demo URL to `https://youtu.be/F_WbzKr7qJQ`

**Changes:**
- `src/text_to_display.ts`: Updated link in the intro section

## 2026-01-26

### Added: Save Table as Image Button

- New "Save table as image" button exports the probability table as a high-resolution PNG (2x pixel ratio)
- Button appears on its own row below the "Save translated constraints" and "Save SMTLIB input" buttons
- Only appears when a model is found (SAT result)
- The other two save buttons now appear for all solver results (SAT, UNSAT, cancelled, etc.)

**Changes:**
- `package.json`: Added `html-to-image` dependency
- `src/text_to_display.ts`: Added import and button logic in `start_search_solver`

### Simplified: Timeout Input

- Replaced hours/minutes/seconds fields with a single "seconds" field
- Default: 60 seconds, range: 1-3600 seconds

**Changes:**
- `src/text_to_display.ts`: Simplified `timeout()` function to single seconds input
- `tests/test_ids.ts`: Removed unused `hours` and `minutes` test IDs
- `tests/simple.spec.ts`: Updated `set_timeout()` helper function

## 2026-01-25

### Updated: Video Demo Link

- Changed video demo URL to `https://youtu.be/KKVGHH0zCQM`
- Link text changed from "brief video demo" to "Here"

**Changes:**
- `src/text_to_display.ts`: Updated link in the intro section

### Added: Demo Text File Download Link

- Added link to download the demo text file after the video demo sentence
- Link points to `https://fitelson.org/PrSAT/PrSAT_3.0_demo_examples.txt`

**Changes:**
- `src/text_to_display.ts`: Added download link in the intro section

### Changed: Consistent State Variable Naming

- State variables now use `a_i` naming (1-indexed) throughout the application
- Previously, saved constraints and SMTLIB output used `s_i` (0-indexed) while the HTML display used `a_i` (1-indexed)
- Now all outputs are consistent: `a_1`, `a_2`, etc.

**Changes:**
- `src/pr_sat.ts`: `state_index_id()` now returns `a_${index + 1}` instead of `s_${index}`
- `src/z3_integration.ts`: `model_to_assigned_exprs()` now converts 1-indexed variable names back to 0-indexed internal indices when parsing Z3 model output

### Improved: Immediate Display of Translated Constraints

- Translated constraints now appear immediately when "Find Model" is pressed, before the solver starts searching
- Previously, constraints only appeared after the solver finished
- Save buttons ("Save translated constraints", "Save SMTLIB input") appear once solving completes

**Changes:**
- `src/z3_integration.ts`: Added `onTranslated` callback to `SolverOptions2`
- `src/text_to_display.ts`: Updated `start_search_solver` to display constraints via the callback

### Fixed: Cancel/Timeout Now Preserves Display

- Translated constraints and probability table now remain visible after cancel or timeout
- Previously, cancelling a search would clear the bottom part of the page

**Root Cause:** When Z3 reinitializes during cancel, it triggered `invalidate()` while state was still 'looking', which set state to 'waiting' and cleared the display.

**Changes:**
- `src/z3_integration.ts`: Z3 now reinitializes after any cancel, ensuring clean state for next search
- `src/text_to_display.ts`:
  - `invalidate()` now skips when state is 'looking' to prevent clearing display during cancel
  - Removed page reload from `cancel_fallback` - Z3 reinitialization is sufficient
  - Exception state now re-enables the "Find Model" button

### Added: Clear Button for Evaluate Model

- Added "Clear" button next to "Evaluate model" heading
- Clicking it resets the section to its initial state (one empty input box)

**Changes:**
- `src/text_to_display.ts`: Added `clear_all()` function and Clear button in `model_evaluators()`

## 2026-01-24

### Updated: Video Demo Link

- Changed video demo link to `https://www.youtube.com/watch?v=HkccWiMYI5Q`

## 2026-01-23

### Updated: Z3 Solver

- Upgraded `z3-solver` npm package from 4.14.0 to 4.15.4
- Updated WASM files in `public/` and `dist/` directories

## 2026-01-22

### Fixed: iOS Safari Compatibility

**Problem:** The app was showing "Unexpected Exception! [object Event]" on iOS Safari, while working fine on desktop browsers.

**Root Cause:** Two issues were identified:
1. CSS `@import` for Google Fonts conflicted with cross-origin isolation headers required by Z3's SharedArrayBuffer
2. The server (ICDSoft/Apache) needed specific headers to enable SharedArrayBuffer on mobile Safari

**Changes:**

#### `src/style.css`
- Removed `@import url('https://fonts.googleapis.com/...')` statement
- Google Fonts CSS imports break cross-origin isolation (COEP) on iOS Safari

#### `index.html`
- Changed page title from "Vite + TS" to "PrSAT 3.0"
- Added Google Fonts via `<link>` tags with `crossorigin` attribute (compatible with COEP)

#### `src/text_to_display.ts`
- Improved `window.onerror` handler to provide meaningful error messages
- Added specific detection for Z3 WebAssembly loading failures
- Error messages now include source location (file:line:column)

#### `dist/.htaccess` (new file)
- Added Apache configuration for proper WASM support and cross-origin isolation
- **Important:** This file must be uploaded to the server with the dist folder

### Notes

- The `.htaccess` file is required for iOS Safari compatibility on Apache servers (e.g., ICDSoft)
- GitHub Pages (imapersonman.github.io) handles these headers automatically
- Desktop browsers are more lenient with cross-origin isolation requirements

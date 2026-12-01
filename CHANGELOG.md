# TwistPrSAT changelog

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

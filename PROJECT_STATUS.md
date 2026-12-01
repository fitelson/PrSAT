# TwistPrSAT project status

Updated: 2026-12-01 (test counts; the December 2026 review fixes are in CHANGELOG.md)

## Current implementation

- Separate local worktree on branch `twistprsat-full`, based on the current
  PrSAT architecture and reduced to the production Z3-only solver policy.
- Exact six-valued `LET_K+` semantics with values `T,t,b,f,F,n`, De Morgan
  negation, reliability, conjunction, disjunction, implication, and derived
  biconditional/classical negation.
- Base-six truth tables and positive-extension probability translation.
- Z3 adapter and model evaluator; Random Search, browser equation solving, and
  Maple integration have been removed.
- The public interface and production runtime expose only `LET_K+` twist
  semantics through Z3; there is no solver selector.
- The inherited three-valued semantic modules and tests have been removed from
  this dedicated worktree.
- The public header contains a detailed quick-start guide covering syntax,
  coordinates, six region formulas, solvers, regularity, definedness, resource
  limits, and model evaluation.
- A linked, ready-to-load `TwistPrSAT_examples.txt` file specifies the uniform
  six-region model and its derived coordinates and conditional probabilities.
- A theorem-challenge index explains eleven separately loadable UNSAT files
  and three SAT countermodels. The pack includes Proposition 4, Ax1.4,
  Corollaries 2-3, Proposition 2, the gap-glut balance identity, and models
  witnessing conflict, uncertainty, and De Morgan noncomplementarity.
- `TwistPrSAT_all_examples.txt` consolidates the uniform six-region model and
  all fourteen theorem/countermodel examples in one labeled master file.
- Public deployment completed at `https://fitelson.org/PrSAT/twist/`.

## Verification gate

- `npx tsc --noEmit`
- `npm run lint`
- `npm run build`
- full serialized Vitest suite
- full Chromium Playwright suite
- post-deployment HTTP, asset, Z3-ready, and Z3-solve checks

## Mathematical certificates

- Every entry of the published unary and `6 x 6` binary truth tables.
- The six singleton regions induced by one formula.
- Proposition 1's positive/negative/reliable extension constraints.
- Proposition 4's reliable-excluded-middle bound, bottom particle,
  classical-negation complement law, and inclusion-exclusion axiom.
- Corollaries 1-3 recovering the one-, three-, and six-dimensional
  probability representations.
- `Pr(A)` as the mass of `T,t,b`; negative and reliable extensions as the
  masses of `b,f,F` and `T,F`.
- Example 1's six-category theistic-belief model and its three marginals.
- Figure 5 / Proposition 14's complete 36-cell two-formula partition and
  row/column marginals.
- Z3 glut satisfiability and reliable-conflict unsatisfiability.

## Latest local verification

- TypeScript and ESLint: passed.
- Production build: passed.
- Vitest: 655 passed, 1 skipped, 1 todo across 15 files.
- Chromium Playwright: 32 passed, 1 intentionally skipped.
- Production dependency audit: 0 vulnerabilities.
- Live HTTP and asset checks: passed with HTTP 200 and required COOP/COEP
  headers.
- Live/local `z3-built.wasm` SHA-256 match:
  `2765f5443a5a3a41aace71a82dd954e3b8c885a7d621b50122b1aede0dc8348a`.
- Real-browser Z3 certificate: glut constraints SAT, six table rows displayed
  in order `T,t,b,f,F,n`, no console errors.

## Scope

The implementation covers probability satisfiability and model evaluation.
Jeffrey-update calculation is not included in version 1.0; it should be added
only using normalized target vectors and set-level update definitions.

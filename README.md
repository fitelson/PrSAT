# PrSAT 3.1

PrSAT (the Probability Table Generator) checks whether a set of probabilistic
constraints, such as `Pr(A | B) > Pr(A)`, can be satisfied. It runs entirely in
the browser: the constraints are translated to real arithmetic and solved with
the Z3 SMT solver (version 5.5.0, compiled to WebAssembly). If the constraints
are satisfiable it shows a probability model; if not, it reports UNSAT.

- Use it: https://fitelson.org/PrSAT/dist/
- Syntax, usage and references: https://fitelson.org/PrSAT/
- Changes: [CHANGELOG.md](CHANGELOG.md). Licence: [LICENSE](LICENSE).

This branch, `prsat-3.0`, holds the public classical PrSAT 3.1 app and is the
repository's default branch. (The branch name is older than the 3.1 release.)
Branch `main` holds a different, experimental 3.1 app.

## Contributors

- [Koissi Adjorlolo](https://github.com/imapersonman)
- [Claude](https://claude.ai/code) (AI pair programmer)
- [Codex](https://openai.com/codex/) (AI pair programmer)
- [Gemini 4 Neon](https://deepmind.google/technologies/gemini/) (AI pair programmer — PrSAT 3.1 exact structural reductions and solver optimizations)
- [Branden Fitelson](https://github.com/fitelson)

## Installation

### Requirements

- (Optional) [Visual Studio Code (VSCode)](https://code.visualstudio.com)
  - Any plain-text editor and terminal will do.
- [Node + NVM](https://nodejs.org/en/download): Node 22.22.2 or later in the
  22 line, 24.15 or later in the 24 line, or 26 and later; npm 12.2 or later
  (see `engines` in `package.json`).

### Steps
1. Open your terminal of choice (could be in VSCode).
2. Navigate to desired directory.
3. Run `git clone https://github.com/fitelson/PrSAT.git`.
4. Run `cd PrSAT`.
5. Run `npm install`.

## Running the development server

```
npm run dev
```

A link to PrSAT running locally will appear in your terminal.

## Building and testing

```
npm run build       # type check and build the app into dist/
npm run lint        # ESLint
npm run test:unit   # unit tests (they run the real Z3 engine)
npm run test:e2e    # browser tests (Chromium, starts its own dev server)
```

A push runs lint, the build, unit tests and Chromium tests on the pushed
commit (PrSAT checks), plus the separate family browser contracts.

The build copies Z3's WebAssembly unchanged. The browser loader uses
Emscripten's postMessage mailbox on the page and stops its worker pool
on failed startup. Recheck both hooks in `scripts/copy-z3.mjs` on Z3 upgrades.

# Resistance and graph minors (under review)

[All papers](../README.md)

## Paper

- [Effective resistance and distance under exclusion of a complete bipartite minor](paper.pdf)

## Proof guide

[Lean project](lean/)

- [Full library](lean/PlanarCover.lean)
- [Main statements and bounds](lean/PlanarCover/ResistanceResults.lean)
- [Examples](lean/PlanarCover/ResistanceExamples.lean)
- [Strip construction](lean/PlanarCover/ResistanceStrip.lean)

## Build

With Git and [Elan](https://github.com/leanprover/elan) installed, run these commands from this project directory.
The toolchain file pins Lean 4.32.1. The Lake manifest pins Mathlib.

```sh
cd lean
lake exe cache get
lake build
```

## Inspect the formal statements

From `lean/`, run the [declaration checks](lean/Statements.lean) to inspect theorem types and axiom dependencies.

```sh
lake env lean Statements.lean
```

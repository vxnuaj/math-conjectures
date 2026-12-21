# Small coefficient caps (under review)

[All papers](../README.md)

## Paper

- [Small coefficient caps for Rademacher sums and Boolean Fourier weight](paper.pdf)

## Proof guide

[Lean project](lean/)

- [Full library](lean/SmallCaps.lean)
- [Paired formulas](lean/SmallCaps/Specification.lean)
- [First-moment bounds](lean/SmallCaps/Envelopes.lean)
- [Majority stability](lean/SmallCaps/FourierSaturation.lean)

## Build

With Git and [Elan](https://github.com/leanprover/elan) installed, run these commands from this project directory.
The toolchain file pins Lean 4.32.1. The Lake manifest pins Mathlib.

```sh
cd lean
lake exe cache get
lake build
```

## Inspect the formal statements

From `lean/`, run the [declaration checks](lean/Audit.lean) to inspect theorem types and axiom dependencies.

```sh
lake env lean Audit.lean
```

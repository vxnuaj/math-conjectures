# Finite Khintchine inequalities (under review)

[All papers](../README.md)

## Paper

- [Extremizers and stability for finite Rademacher sums below the cubic moment](paper.pdf)

## Proof guide

[Lean project](lean/)

- [Full library](lean/EvenKhintchine.lean)
- [Even lengths](lean/EvenKhintchine/Even.lean)
- [Odd lengths](lean/EvenKhintchine/AllWinner.lean)
- [Crossing estimates](lean/EvenKhintchine/LatticeCrossing.lean)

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

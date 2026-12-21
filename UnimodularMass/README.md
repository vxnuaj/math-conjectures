# Unimodular fibers and contingency tables (under review)

[All papers](../README.md)

## Papers

- [Entropy on unimodular fibers and Jensen bounds for contingency tables](paper.pdf)
- [Prescribed marginals and approximate vector balance](balancing.pdf) (supplement)

## Proof guide

The paper and supplement share one [Lean project](lean/).

- [Local mass](lean/Theorem.lean)
- [Refined bounds](lean/FlatFiber.lean)
- [Table counts](lean/TreeCounts.lean)
- [Network flows](lean/NetworkFlows.lean)
- [Question 1.6](lean/Question.lean)
- [Methods supplement](lean/BalancedSlots.lean)

## Build

With Git and [Elan](https://github.com/leanprover/elan) installed, run these commands from this project directory.
The toolchain file pins Lean 4.32.1. The Lake manifest pins Mathlib.

```sh
cd lean
lake exe cache get
lake build
```

## Inspect the formal statements

From `lean/`, run the [declaration checks](lean/Axioms.lean) to inspect theorem types and axiom dependencies.

```sh
lake env lean Axioms.lean
```

# Morell–Skutella (under review)

[All papers](../README.md)

## Paper

- [The exact destination threshold for two-sided single-source unsplittable flow rounding](destination-threshold.pdf)

## Proof guide

[Lean project](lean/)

- [Full library](lean/Msverify.lean)
- [Destination threshold](lean/Msverify/DestinationThreshold.lean)
- [Three destinations](lean/Msverify/K3/Independent/RankThree.lean)
- [Four destinations](lean/Msverify/Counterexample/SharperFour.lean)

## Build

With Git and [Elan](https://github.com/leanprover/elan) installed, run these commands from this project directory.
The toolchain file pins Lean 4.32.1. The Lake manifest pins Mathlib.

```sh
cd lean
lake exe cache get
lake build
```

## Replay the proofs

The `proofs/` directory in the paper is named `lean/` here. For an optional full kernel replay, run the following command from `lean/` after the build.

```sh
LEAN_NUM_THREADS=4 lake env leanchecker --fresh -v Msverify
```

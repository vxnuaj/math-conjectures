# Cube covers and hypergraph products (under review)

[All papers](../README.md)

## Papers

- [Maximum partite subgraphs of hypergraph products](partite.pdf)
- [Multiple covers of hypergraph products and their demand thresholds](paper.pdf)
- [Multiple covers of coordinate faces](cube.pdf)
- [Hitting maximal singular affine flats and covering the ternary cube](flats.pdf)

## Proof guide

All four papers use the same [Lean project](lean/).

- [Partite subgraphs](lean/Covering/SharpCut.lean)
- [Demand thresholds](lean/Covering/Universal.lean)
- [Coordinate faces](lean/Covering/CubeLimit.lean)
- [Singular flats](lean/Covering/FlatMinimum.lean)
- [Ternary boxes](lean/Covering/Boxes.lean)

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

To check the [additional finite bound](lean/extensions/Window.lean), run this command from the same directory.

```sh
lake env lean extensions/Window.lean
```

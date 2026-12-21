# Colorful Ferrers inequalities (under review)

[All papers](../README.md)

## Paper

- [Weighted Ferrers bounds and polynomial stability for colorful complexes](paper.pdf)

## Proof guide

[Lean project](lean/)

- [Weighted inequality and equality](lean/Signed/Main.lean)
- [Sharp gap and attainment](lean/Completion/Maximum.lean)
- [Stability](lean/Completion/Stability.lean)
- [Isometric families](lean/Completion/Isometric.lean)

## Build

With Git and [Elan](https://github.com/leanprover/elan) installed, run these commands from this project directory.
The toolchain file pins Lean 4.32.1. The Lake manifest pins Mathlib.

```sh
cd lean
lake exe cache get
lake build
```

## Inspect the formal statements

From `lean/`, run the [declaration checks](lean/AuditAll.lean) to inspect theorem types and axiom dependencies.

```sh
lake env lean AuditAll.lean
```

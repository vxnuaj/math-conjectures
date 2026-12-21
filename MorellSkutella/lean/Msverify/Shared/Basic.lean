/-
# Basic.lean — Layer 1/2: finite digraphs, flows, divergence

Manuscript correspondence: MANUSCRIPT.md §0 (D0.1, D0.3).

Model: a finite directed multigraph is a finite arc type `A`, a vertex
type `V` with decidable equality, and maps `tail head : A → V`. Parallel
arcs are naturally supported (distinct elements of `A` may share
endpoints). Arc-indexed quantities are functions `A → M`.

Mathlib survey (documented per audit Part XIII): Mathlib's `SimpleGraph`
has no parallel arcs and no directed-flow API in the needed form, and
`Quiver` carries no summation API for flows; there is no off-the-shelf
network-flow-with-lower-bounds theory. We therefore use the minimal
tail/head encoding and Mathlib only for `Finset` big operators and
order/field lemmas.

Assumptions not encoded by typeclass inference: none in this file.
Exactly equivalent to the manuscript definitions: YES (divergence
convention `out − in`, D0.3).
-/
import Mathlib

namespace Msverify

variable {V A M : Type*} [Fintype A] [DecidableEq V]

/-- Divergence of an arc function at a vertex: out-sum minus in-sum.
Matches MANUSCRIPT.md D0.3: `div(f)(v) = f(δ⁺(v)) − f(δ⁻(v))`. -/
def div [AddCommGroup M] (tail head : A → V) (f : A → M) (v : V) : M :=
  ∑ a ∈ Finset.univ.filter (fun a => tail a = v), f a
    - ∑ a ∈ Finset.univ.filter (fun a => head a = v), f a

end Msverify

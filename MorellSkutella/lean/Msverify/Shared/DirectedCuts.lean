/-
# DirectedCuts.lean — Layer 2: cuts and the crossing identity

Manuscript correspondence: MANUSCRIPT.md §1, Lemma F2 (crossing identity):
for any arc function `f` and vertex set `S`,
`∑_{v∈S} div f v = f(δ⁺(S)) − f(δ⁻(S))`.
Proved from finite-sum rearrangement only (audit Part XIII Layer 2).

Imported Mathlib results used here:
`Finset.sum_sub_distrib`, `Finset.sum_fiberwise_eq_sum_filter`,
`Finset.sum_filter_add_sum_filter_not`, `Finset.filter_filter`,
`Finset.filter_congr`.

Assumptions not encoded by typeclass inference: none.
Exactly equivalent to the manuscript statement: YES.
-/
import Msverify.Shared.Basic

namespace Msverify

variable {V A M : Type*} [Fintype A] [DecidableEq V] [AddCommGroup M]
variable (tail head : A → V)

/-- `δ⁺(S)`: arcs leaving `S` (tail in, head out). -/
def outCut (S : Finset V) : Finset A :=
  Finset.univ.filter (fun a => tail a ∈ S ∧ head a ∉ S)

/-- `δ⁻(S)`: arcs entering `S` (tail out, head in). -/
def inCut (S : Finset V) : Finset A :=
  Finset.univ.filter (fun a => tail a ∉ S ∧ head a ∈ S)

/-- **Lemma F2 (crossing identity).** Summing the divergence over `S`
counts leaving arcs positively, entering arcs negatively; internal arcs
cancel. Proof: pure finite-sum rearrangement. -/
theorem crossing_identity (f : A → M) (S : Finset V) :
    ∑ v ∈ S, div tail head f v
      = ∑ a ∈ outCut tail head S, f a - ∑ a ∈ inCut tail head S, f a := by
  classical
  unfold div outCut inCut
  rw [Finset.sum_sub_distrib]
  rw [Finset.sum_fiberwise_eq_sum_filter Finset.univ S tail f]
  rw [Finset.sum_fiberwise_eq_sum_filter Finset.univ S head f]
  have etail : Finset.univ.filter (fun a : A => tail a ∈ S)
      = Finset.univ.filter (fun a => tail a ∈ S ∧ head a ∈ S)
        ∪ Finset.univ.filter (fun a => tail a ∈ S ∧ head a ∉ S) := by
    ext a; simp; tauto
  have ehead : Finset.univ.filter (fun a : A => head a ∈ S)
      = Finset.univ.filter (fun a => tail a ∈ S ∧ head a ∈ S)
        ∪ Finset.univ.filter (fun a => tail a ∉ S ∧ head a ∈ S) := by
    ext a; simp; tauto
  have dtail : Disjoint
      (Finset.univ.filter (fun a : A => tail a ∈ S ∧ head a ∈ S))
      (Finset.univ.filter (fun a => tail a ∈ S ∧ head a ∉ S)) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    simp at ha hb
    tauto
  have dhead : Disjoint
      (Finset.univ.filter (fun a : A => tail a ∈ S ∧ head a ∈ S))
      (Finset.univ.filter (fun a => tail a ∉ S ∧ head a ∈ S)) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    simp at ha hb
    tauto
  rw [etail, Finset.sum_union dtail, ehead, Finset.sum_union dhead]
  abel

/-- Specialization used throughout MANUSCRIPT.md §3–§9: if
`δ⁺(S) = ∅` (successor-closed `S`), the entering sum equals minus the
enclosed divergence. -/
theorem inCut_sum_of_successor_closed (f : A → M) (S : Finset V)
    (h : outCut tail head S = ∅) :
    ∑ a ∈ inCut tail head S, f a = - ∑ v ∈ S, div tail head f v := by
  have hc := crossing_identity tail head f S
  rw [h, Finset.sum_empty, zero_sub] at hc
  rw [hc, neg_neg]

end Msverify

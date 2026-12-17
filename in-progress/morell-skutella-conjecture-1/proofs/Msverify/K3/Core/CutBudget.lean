/- Cut criterion around a real vector with controlled excess over finite uppers. -/
import Msverify.K3.Core.NearSupply

namespace Msverify.K3.Caps

variable {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
  {tail head : A → V}

omit [DecidableEq A] in
theorem budget {L : A → ℤ} {U : A → ExtendedUpper} {b : V → ℤ}
    (hv : ExtendedBoundsValid L U) (hb : ∑ v, b v = 0)
    (z e : A → ℝ) {h : ℝ} (hh : 0 < h)
    (hl : ∀ a, h * L a ≤ z a)
    (hu : ∀ a u, U a = some u → z a ≤ h * u + e a)
    (hg : ∀ S : Finset V, h * (∑ v ∈ S, b v : ℤ) + (∑ a ∈ outCut tail head S, e a) <
      (∑ v ∈ S, div tail head z v) + h) :
    ∃ n, ExtendedBoundedTransshipment tail head L U b n := by
  apply extendedBoundedTransshipment_of_cut tail head hv hb
  intro S
  by_cases he : ∃ a ∈ outCut tail head S, U a = none
  · exact Or.inl he
  push Not at he
  right
  have ho : ∑ a ∈ outCut tail head S, z a ≤
      ∑ a ∈ outCut tail head S, (h * ((U a).getD 0 : ℝ) + e a) := by
    apply Finset.sum_le_sum
    intro a ha
    have H := he a ha
    cases hU : U a with
    | none => exact False.elim (H hU)
    | some u => exact hu a u hU
  have hi := Finset.sum_le_sum (s := inCut tail head S) (fun a _ => hl a)
  rw [Finset.sum_add_distrib,← Finset.mul_sum] at ho
  rw [← Finset.mul_sum] at hi
  have H := hg S
  rw [crossing_identity] at H
  apply Int.lt_add_one_iff.mp
  have hf : (∑ v ∈ S, (b v : ℝ)) <
      (∑ a ∈ outCut tail head S, ((U a).getD 0 : ℝ)) -
      (∑ a ∈ inCut tail head S, (L a : ℝ)) + 1 := by
    apply lt_of_mul_lt_mul_left _ hh.le
    push_cast at H
    linarith
  exact_mod_cast hf

end Msverify.K3.Caps

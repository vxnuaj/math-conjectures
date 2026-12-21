import Covering.Score

/- Finite lower bound for the proposed transition estimate. No distributional
   approximation, limiting step or random cover construction is assumed here. -/
open Finset
namespace Covers.Lower
noncomputable section
open Classical
variable {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
variable (A : Finset (Finset W)) (f : W → W) (t : ℕ)

/-- Number of original edges whose image occurs at most u times. -/
def lightMass (u : ℕ) : ℕ :=
  ∑ e ∈ labels A f, if (fiber A f e).card ≤ u then (fiber A f e).card else 0

omit [Fintype W] in
theorem massTotal : ∑ e ∈ labels A f, (fiber A f e).card = A.card := by
  have h : ∀ a ∈ A, a.val.map f ∈ labels A f := by
    intro a ha
    exact mem_image_of_mem (fun a : Finset W => a.val.map f) ha
  simpa [fiber] using sum_fiberwise_of_maps_to h (fun _ => (1 : ℕ))

omit [Fintype W] in
theorem cutoff (D : ℕ) :
    D * numerator A f t ≤ D * lightMass A f (D*t) + A.card := by
  unfold numerator lightMass
  rw [← massTotal A f, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun e _ => ?_
  unfold cap
  split
  · exact (Nat.mul_le_mul_left D (min_le_right _ _)).trans (Nat.le_add_right _ _)
  · rename_i h
    rw [Nat.mul_zero, zero_add]
    exact (Nat.mul_le_mul_left D (min_le_left _ _)).trans (le_of_not_ge h)

theorem cutoffLower (S : Finset (Multiset V)) {r : ℕ} (sub : S ⊆ complete V r)
    (k D : ℕ) (proper : ∀ a ∈ A, (a.val.map f).Nodup)
    (hit : covers A t S) (big : threshold A k < Fintype.card V) :
    D * ((k-1)*t*(Fintype.card V).choose r) ≤
      k * (D * lightMass A f (D*t) + A.card) * S.card := by
  have h := Nat.mul_le_mul_left D (cappedLower A f t S sub k proper hit big)
  rw [← mul_assoc D (k * numerator A f t), mul_left_comm D k] at h
  exact h.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (cutoff A f t D)))

end
end Covers.Lower

#print Covers.Lower.lightMass
#check Covers.Lower.cutoffLower
#check Covers.Lower.massTotal
#print axioms Covers.Lower.massTotal
#check Covers.Lower.cutoff
#print axioms Covers.Lower.cutoff
#print axioms Covers.Lower.cutoffLower

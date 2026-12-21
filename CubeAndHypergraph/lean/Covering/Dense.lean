import Covering.Atoms
import Covering.Rows

/-! Row estimates that remain sharp at large demand. A repeated color is
forced. Every unforced multiset then has controlled multiplicity, regardless
of whether its coloring is proper on other product edges. -/
noncomputable section
open Finset Real
namespace Covers.Product
open Blocks Classical
variable {W I C X : Type} [DecidableEq W] [Fintype I] [DecidableEq I]
  [DecidableEq C] [DecidableEq X] {E : I → Type} [∀ i, Fintype (E i)] [∀ i, Nonempty (E i)]
  (A : ∀ i, E i → Finset W)

def spread (b : ℕ) (z : ℝ) :=
  ∃ U : Finset I, (∀ i ∈ U, 2 ≤ homNumber (A i)) ∧
    z * (Fintype.card (∀ i, E i) * exp (-(gap b * U.card))) ≤ 1

def feasible (b t : ℕ) (z p L : ℝ) :=
  2*b^2*t ≤ Fintype.card (∀ i, E i) ∨
    (t ≤ Fintype.card (∀ i, E i) ∧ L ≤ z * Fintype.card (∀ i, E i) ∧
      1 ≤ p * base b ∧ spread A b z)

lemma base_pos {b : ℕ} (hb : 1 ≤ b) : 1 ≤ base b := Nat.pow_pos hb

lemma weight_ge {b : ℕ} (hb : 1 ≤ b) (x : Multiset C) :
    1 ≤ (weight (base b) x : ℝ) := by
  exact_mod_cast (show 1 ≤ weight (base b) x from Nat.pow_pos (base_pos hb))

omit [∀ i, Nonempty (E i)] in
private lemma mass_sum (F : (∀ i, E i) → X) (p z : ℝ) :
    ∑ x ∈ univ.image F, z * ((Cap.fiber F x).card : ℝ) * p =
      p * (z * Fintype.card (∀ i, E i)) := by
  have hh : ∀ i ∈ (univ : Finset (∀ i, E i)), F i ∈ univ.image F :=
    fun _ => mem_image_of_mem _
  have hg := sum_fiberwise_of_maps_to hh (fun _ => (1 : ℝ))
  simp only [sum_const, nsmul_eq_mul, card_univ, mul_one] at hg
  unfold Cap.fiber
  rw [← sum_mul, ← mul_sum, hg, mul_comm]

theorem protect_adjust (f : I × W → C) {b t : ℕ} (hb : 1 ≤ b)
    (bound : ∀ i, Fintype.card (E i) ≤ b)
    {z p L : ℝ} (ht : feasible A b t z p L) (hz : 0 ≤ z) (hp : 0 ≤ p)
    (hl : floorScore A z L) (F : (∀ i, E i) → X)
    (v : X → Multiset C) (hv : ∀ i, v (F i) = lab A f i) :
    let prob := fun x => chance b p (v x)
    t ≤ (univ.filter fun i => prob (F i) = 1).card ∨
    p * L ≤ ∑ x ∈ univ.image F, Sample.adjusted z prob F x * prob x := by
  intro prob
  rcases ht with hs | ⟨ht,hL,hpB,U,hU,hc⟩
  · apply (protect A f hb bound hs hz hp hl F v hv).imp_right
    intro h
    refine h.trans (sum_le_sum fun x _ =>
      mul_le_mul_of_nonneg_right (Sample.adjusted_ge ..) (chance_mem b hp _).1)
  have hprob (x) : min p 1 ≤ prob x :=
    min_le_min (le_mul_of_one_le_right hp (weight_ge hb _)) le_rfl
  rcases le_total 1 p with h|h
  · left
    have e (x) : prob x = 1 := le_antisymm (chance_mem b hp _).2
      ((le_min h le_rfl).trans (hprob x))
    simpa [e] using ht
  right
  have he (x) : Sample.adjusted z prob F x = z * (Cap.fiber F x).card := by
    unfold Sample.adjusted
    split
    · rfl
    next hne =>
      have hn : (v x).Nodup := by
        by_contra h'
        have high : base b ≤ weight (base b) (v x) := by
          simpa only [pow_one, weight] using Nat.pow_le_pow_right (base_pos hb)
            (show 1 ≤ defect (v x) from defect_pos _ h')
        exact hne (min_eq_right (hpB.trans (mul_le_mul_of_nonneg_left
          (by exact_mod_cast high) hp)))
      have hsub : Cap.fiber F x ⊆ Cap.fiber (lab A f) (v x) := by
        intro e hh
        exact Cap.mem_fiber.mpr (by rw [← hv, Cap.mem_fiber.mp hh])
      have hsize : ((Cap.fiber F x).card : ℝ) ≤ (Cap.fiber (lab A f) (v x)).card :=
        by exact_mod_cast card_le_card hsub
      exact min_eq_left ((mul_le_mul_of_nonneg_left
        (hsize.trans (simple_fiber A hb bound U hU f hn)) hz).trans hc)
  apply (mul_le_mul_of_nonneg_left hL hp).trans
  rw [← mass_sum F]
  apply sum_le_sum
  intro x _
  rw [he]
  exact mul_le_mul_of_nonneg_left ((min_eq_left h).ge.trans (hprob x)) (by positivity)
end Covers.Product

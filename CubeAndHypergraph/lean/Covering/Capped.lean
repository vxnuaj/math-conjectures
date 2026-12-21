import Covering.Sampling

/-!
Capped image counts for a finite family of original edges. The scale z = 1/t
gives the score in the product theorem. Larger scales let us interpolate
between meeting a demand once and meeting the counting bound sharply.
-/

open Finset
namespace Covers.Cap
noncomputable section
open Classical

variable {E X Y Z : Type} [Fintype E] [DecidableEq X] [DecidableEq Y]

def fiber (f : E → X) (x : X) := univ.filter fun e => f e = x
def term (z : ℝ) (f : E → X) (x : X) := min (z * (fiber f x).card) 1
def score (z : ℝ) (f : E → X) := ∑ x ∈ univ.image f, term z f x
def share (z : ℝ) (f : E → X) (e : E) :=
  min z ((fiber f (f e)).card : ℝ)⁻¹

@[simp] theorem mem_fiber {f : E → X} {e : E} {x : X} :
    e ∈ fiber f x ↔ f e = x := by simp [fiber]

theorem term_mem {z : ℝ} (hz : 0 ≤ z) (f : E → X) (x : X) :
    term z f x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_min (mul_nonneg hz (by positivity)) zero_le_one, min_le_right _ _⟩

theorem share_nonneg {z : ℝ} (hz : 0 ≤ z) (f : E → X) (e : E) :
    0 ≤ share z f e := le_min hz (by positivity)

theorem sum_share (z : ℝ) (f : E → X) (x : X) :
    ∑ e ∈ fiber f x, share z f e = term z f x := by
  let m : ℝ := (fiber f x).card
  calc
    _ = ∑ _ ∈ fiber f x, min z m⁻¹ := by
      refine sum_congr rfl fun e he => ?_
      simp only [share, mem_fiber.mp he, m]
    _ = min z m⁻¹ * m := by rw [sum_const, nsmul_eq_mul,mul_comm]
    _ = term z f x := by
      have hm : 0 ≤ m := Nat.cast_nonneg _
      rcases hm.eq_or_lt with h|h
      · change _ = min (z*m) 1
        rw [← h,mul_zero,mul_zero,min_eq_left zero_le_one]
      rw [min_mul_of_nonneg _ _ hm, inv_mul_cancel₀ h.ne']
      rfl

theorem score_eq (z : ℝ) (f : E → X) :
    score z f = ∑ e, share z f e := by
  have h : ∀ e ∈ (univ : Finset E), f e ∈ univ.image f := fun e => mem_image_of_mem _
  simp_rw [score, ← sum_share, fiber]
  exact sum_fiberwise_of_maps_to h _

theorem score_congr (z : ℝ) {f : E → X} {g : E → Y}
    (h : ∀ a b, f a = f b ↔ g a = g b) : score z f = score z g := by
  rw [score_eq, score_eq]
  simp only [share, fiber, h]

theorem score_mono {z w : ℝ} (h : z ≤ w) (f : E → X) : score z f ≤ score w f := by
  rw [score_eq, score_eq]
  exact sum_le_sum fun e _ => min_le_min h le_rfl

theorem score_le (z : ℝ) (f : E → X) : score z f ≤ z * Fintype.card E := by
  rw [score_eq]
  apply (sum_le_sum (s := univ) fun e _ =>
    show share z f e ≤ z from min_le_left _ _).trans
  rw [sum_const, card_univ, nsmul_eq_mul, mul_comm]

theorem score_ge_one [Nonempty E] {z : ℝ} (f : E → X)
    (h : 1 ≤ z * Fintype.card E) : 1 ≤ score z f := by
  have pos : (0 : ℝ) < Fintype.card E := by exact_mod_cast Fintype.card_pos
  rw [score_eq]
  apply le_trans _ (sum_le_sum (s := univ) (f := fun _ => (Fintype.card E : ℝ)⁻¹)
    (g := share z f) ?_)
  · rw [sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel₀ pos.ne']
  intro e _
  apply le_min
  · exact (inv_le_iff_one_le_mul₀ pos).mpr h
  · have he : (0 : ℝ) < (fiber f (f e)).card := by
      exact_mod_cast card_pos.mpr ⟨e,mem_fiber.mpr rfl⟩
    exact inv_anti₀ he (by exact_mod_cast card_le_univ _)

/-- If the original index and the coarser label can be recovered separately
after appending advice, the saturated mass loses at most the advice alphabet. -/
theorem restrict_le [Fintype Z] [DecidableEq Z] {z : ℝ} (hz : 0 ≤ z)
    (g : E → Y) (f : E → X) (J : E → E) (B : E → Z)
    (hinj : ∀ i j, B i = B j → J i = J j → i = j)
    (hrec : ∀ i j, B i = B j → f (J i) = f (J j) → g i = g j)
    (T : Finset X) (hT : ∀ i, f (J i) ∈ T) :
    score z g ≤ Fintype.card Z * ∑ x ∈ T, term z f x := by
  let pair := fun i => (B i, f (J i))
  have maps : ∀ i ∈ univ, pair i ∈ univ ×ˢ T :=
    fun i _ => mem_product.mpr ⟨mem_univ _,hT i⟩
  rw [score_eq, ← sum_fiberwise_of_maps_to maps, sum_product, ← card_univ,
    ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun y _ => sum_le_sum fun x _ => ?_
  let C := univ.filter fun i => pair i = (y,x)
  have hy (i) (hi : i ∈ C) : B i = y ∧ f (J i) = x :=
    Prod.mk.inj (mem_filter.mp hi).2
  apply le_min
  · have hc : C.card ≤ (fiber f x).card := by
      apply card_le_card_of_injOn J
      · exact fun i hi => mem_fiber.mpr (hy i hi).2
      · exact fun i hi j hj => hinj i j ((hy i hi).1.trans (hy j hj).1.symm)
    apply (sum_le_sum (s := C) (fun i _ => show share z g i ≤ z from min_le_left _ _)).trans
    rw [sum_const, nsmul_eq_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hc) hz
  · rcases C.eq_empty_or_nonempty with hc|⟨j,hj⟩
    · change ∑ i ∈ C, share z g i ≤ 1
      simp [hc]
    have hsub : C ⊆ fiber g (g j) := by
      intro i hi
      exact mem_fiber.mpr (hrec i j ((hy i hi).1.trans (hy j hj).1.symm)
        ((hy i hi).2.trans (hy j hj).2.symm))
    apply (sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => share_nonneg hz g i)).trans
    rw [sum_share]
    exact min_le_right _ _

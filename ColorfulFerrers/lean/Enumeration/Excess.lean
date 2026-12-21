import Enumeration.Overlap

/-!
# Trace excess as an explicit sum over unordered pairs
-/

open Matrix Finset
noncomputable section
namespace Ferrers.Enumeration
variable {J X : Type} [Fintype J] [LinearOrder J] [Fintype X] [DecidableEq X]

theorem double_sum (f : J → J → ℝ) (symm : ∀ j k, f j k = f k j)
    (zero : ∀ j, f j j = 0) :
    (∑ j, ∑ k, f j k) = 2 * ∑ j, ∑ k, if j < k then f j k else 0 := by
  rw [two_mul]
  conv_rhs => rhs; rw [sum_comm]
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  rcases lt_trichotomy j k with h|h|h
  · simp [h, h.not_gt]
  · subst k; simp [zero]
  · simp [h, h.not_gt, symm k j]

omit [LinearOrder J] in
theorem load_square_full (S : J → Finset X) (p : J → ℝ) :
    ∑ i, load S p i ^ 2 = ∑ j, ∑ k, p j * (p k * (↑(S j ∩ S k).card : ℝ)) := by
  simp only [load, sq, sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  have e (i : X) : (if i ∈ S j then p j else 0) * (if i ∈ S k then p k else 0) =
      if i ∈ S j ∩ S k then p j * p k else 0 := by
    by_cases hj : i ∈ S j <;> by_cases hk : i ∈ S k <;> simp [hj,hk]
  simp only [e, ← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]
  ring

/-- Equation (11), for arbitrary independent slices. -/
theorem trace_excess (W : Matrix X X ℝ) (S : J → Finset X)
    (h : ∀ j, Free W (S j)) (p : J → ℝ) :
    let Q := fun j => spanP W (S j)
    let M := mix Q p
    (M*M).trace - ∑ i, load S p i ^ 2 =
      2 * ∑ j, ∑ k, if j < k then
        p j * p k * ((Q j * Q k).trace - (S j ∩ S k).card) else 0 := by
  let Q := fun j => spanP W (S j)
  let f := fun j k => p j * p k * ((Q j * Q k).trace - (S j ∩ S k).card)
  have symm (j k) : f j k = f k j := by
    unfold f
    rw [mul_comm (p j), trace_mul_comm, inter_comm]
  have zero (j) : f j j = 0 := by
    obtain ⟨a,b⟩ := proj_cut W (h j)
    simp only [f, Q, a.square, b, inter_self, sub_self, mul_zero]
  refine Eq.trans ?_ (double_sum f symm zero)
  rw [load_square_full]
  simp only [mix, sum_mul_sum, Matrix.smul_mul, Matrix.mul_smul, trace_sum, trace_smul,
    smul_eq_mul, ← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by unfold f Q; ring

theorem weighted_excess (W : Matrix X X ℝ) (r : X → ℝ) (hr : ∀ i, 0 ≤ r i)
    (hw : Wᴴ * W = rowGram r) (S : J → Finset X)
    (h : ∀ j, Free W (S j)) (p : J → ℝ) :
    let M := mix (fun j => spanP W (S j)) p
    (M*M).trace - ∑ i, load S p i ^ 2 =
      2 * ∑ j, ∑ k, if j < k then p j * p k *
        ((∑ i ∈ S j \ S k, r i) * (∑ i ∈ S k \ S j, r i) /
        ((1 - ∑ i ∈ S j, r i) * (1 - ∑ i ∈ S k, r i))) else 0 := by
  dsimp only
  rw [trace_excess W S h]
  have e (j k) := weighted_overlap r W hw _ _ (h j) (h k) hr
  simp only [e]

theorem uniform_excess {m : ℕ} (W : Matrix (Fin m) (Fin m) ℝ) (hw : Wᴴ * W = uniformG m)
    (hm : 0 < (m:ℝ)) (S : J → Finset (Fin m)) (h : ∀ j, Free W (S j)) :
    let M := mix (fun j => spanP W (S j)) (uniform J)
    (M*M).trace - ∑ i, load S (uniform J) i ^ 2 =
      2 / (Fintype.card J : ℝ)^2 * ∑ j, ∑ k, if j < k then
        ((S j \ S k).card : ℝ) * (S k \ S j).card /
          (((m:ℝ) - (S j).card) * ((m:ℝ) - (S k).card)) else 0 := by
  dsimp only
  rw [trace_excess W S h]
  have e (j k) := uniform_overlap_exact W hw hm _ _ (h j) (h k)
  simp only [e, uniform, mul_sum, mul_ite, mul_zero]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by split <;> ring

end Ferrers.Enumeration

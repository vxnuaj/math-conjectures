import EvenKhintchine.Shape

noncomputable section
namespace EK.Transition
open Finset

variable {n : ℕ} [NeZero n]

/-- Distance in the coordinates y=1+d to the reference with a zero at j. -/
def deletedCost (d : Fin n → ℝ) (j : Fin n) :=
  ∑ i, (d i + if i = j then (1:ℝ) else 0)^2

omit [NeZero n] in
theorem deleted_identity (d : Fin n → ℝ) (j : Fin n) :
    deletedCost d j = mass d - 1 + 2*(1+d j) := by
  have h (i : Fin n) : (d i + if i = j then (1:ℝ) else 0)^2 =
      d i ^ 2 + if i = j then (1 + 2*d j) else 0 := by
    by_cases hi : i = j <;> simp [hi]; ring
  simp [deletedCost,h,sum_add_distrib,mass]
  ring

theorem localized_shape (d : Fin n → ℝ) (hd : ∀ i, -1 ≤ d i)
    {r : ℝ} (hr : 0 ≤ r) :
    ∃ j : Fin n, (∀ i, d j ≤ d i) ∧
      min r 1 * (1 + min (mass d) (deletedCost d j)/4) ≤ quartic d + r*waveCost d := by
  obtain ⟨j,-,hj⟩ := exists_min_image univ d univ_nonempty
  refine ⟨j,fun i => hj i (mem_univ _),?_⟩
  have hh : mass d * (1+d j) ≤ ∑ i, d i^2 * (1+d i) := by
    unfold mass; rw [sum_mul]
    exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
      (add_le_add_right (hj i hi) _) (sq_nonneg _)
  have hc := concentration d
  have hm : 0 ≤ mass d := sum_nonneg fun _ _ => sq_nonneg _
  have hk : 0 ≤ deletedCost d j := sum_nonneg fun _ _ => sq_nonneg _
  have hp : 0 ≤ waveCost d :=
    div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
  have hq : 0 ≤ quartic d := sum_nonneg fun _ _ => by positivity
  have he := deleted_identity d j
  have h : 1 + min (mass d) (deletedCost d j)/4 ≤ quartic d + waveCost d := by
    rcases le_total (mass d) 1 with hs|hs
    · have hprod : 1 + mass d * deletedCost d j ≤ quartic d + waveCost d := by
        rw [he]
        linarith only [hh,hc,wave_lower d hs]
      have hlow : 1/2 ≤ mass d + deletedCost d j := by
        have hi : d j ^ 2 ≤ mass d := single_le_sum (f:=fun i => d i^2)
          (fun i _ => sq_nonneg _) (mem_univ j)
        linarith [sq_nonneg (d j+1/2)]
      rcases le_total (mass d) (deletedCost d j) with hl|hl
      · rw [min_eq_left hl]
        nlinarith [mul_le_mul_of_nonneg_left (show 1/4 ≤ deletedCost d j by linarith) hm]
      · rw [min_eq_right hl]
        nlinarith [mul_le_mul_of_nonneg_left (show 1/4 ≤ mass d by linarith) hk]
    · have h' := mul_le_mul_of_nonneg_right hs (show 0 ≤ 1+d j by linarith [hd j])
      linarith only [min_le_right (mass d) (deletedCost d j),hh,h',he,hc,hp,hk]
  refine (mul_le_mul_of_nonneg_left h (le_min hr zero_le_one)).trans ?_
  rw [mul_add]
  exact add_le_add ((mul_le_mul_of_nonneg_right (min_le_right r 1) hq).trans (one_mul _).le)
    (mul_le_mul_of_nonneg_right (min_le_left r 1) hp)
end EK.Transition

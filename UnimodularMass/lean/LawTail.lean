import RayPrescribed
noncomputable section
open Finset Real Matrix Filter
open scoped Topology
namespace Mass.Rays

theorem compressLaw (p : Law) {x y z : ℤ} (le : min x y ≤ z) (hi : z ≤ max x y) :
    p.p x * p.p y ≤ p.p z * p.p (x+y-z) := by
  rcases (p.nonneg x).eq_or_lt with a|a
  · rw [← a,zero_mul]; exact mul_nonneg (p.nonneg _) (p.nonneg _)
  rcases (p.nonneg y).eq_or_lt with b|b
  · rw [← b,mul_zero]; exact mul_nonneg (p.nonneg _) (p.nonneg _)
  apply Counting.compress _ le hi
  refine ⟨fun i l h => ?_,fun i _ _ => p.lc i⟩
  rcases le_total x y with e|e
  · rw [min_eq_left e] at l
    rw [max_eq_right e] at h
    exact p.interval _ _ _ l h a b
  rw [min_eq_right e] at l
  rw [max_eq_left e] at h
  exact p.interval _ _ _ l h b a

theorem tailStep (p : Law) {c x y : ℤ} (pos : 0 < p.p c)
    (le : min c x ≤ y) (hi : y ≤ max c x) (h : p.p y < p.p c / 2) :
    p.p x ≤ p.p (c+x-y) / 2 := by
  apply le_of_mul_le_mul_left _ pos
  exact (compressLaw p le hi).trans ((mul_le_mul_of_nonneg_right h.le (p.nonneg _)).trans_eq
    (by ring))

theorem tailLaw (p : Law) {c r : ℤ} (hr : 0 < r) (pos : 0 < p.p c)
    (left : p.p (c-r) < p.p c / 2) (right : p.p (c+r) < p.p c / 2)
    {t : ℝ} (ht : 0 < t) (rate : t*r = log 2) (x : ℤ) :
    p.p x ≤ 2 * exp (-t * |(x:ℝ)-c|) := by
  induction h : (x-c).natAbs using Nat.strong_induction_on generalizing x with
  | h l ih =>
    by_cases sm : |x-c| < r
    · have le : |(x:ℝ)-c| < (r:ℝ) := by exact_mod_cast sm
      have smul := mul_lt_mul_of_pos_left le ht
      have b : p.p x ≤ 1 := (Discrete.Prob.le ⟨p.nonneg,p.prob⟩ x)
      refine b.trans ?_
      nth_rw 1 [← exp_zero]
      rw [← exp_log (by norm_num : (0:ℝ) < 2),← exp_add,exp_le_exp]
      linarith
    have step (y : ℤ) (dec : (y-c).natAbs < l) (bound : p.p x ≤ p.p y / 2)
        (eq : |(x:ℝ)-c| = |(y:ℝ)-c| + r) : p.p x ≤ 2 * exp (-t * |(x:ℝ)-c|) := by
      refine bound.trans ((div_le_div_of_nonneg_right (ih _ dec y rfl) (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_)
      rw [eq,mul_add,neg_mul t (r:ℝ),rate,exp_add,exp_neg,exp_log (by norm_num)]
      ring
    rw [abs_lt] at sm
    rcases le_total c x with e|e
    · apply step (c+x-(c+r)) (by omega) (tailStep p pos (by omega) (by omega) right)
      exact_mod_cast show |x-c| = |c+x-(c+r)-c| + r by simp only [← Int.natCast_natAbs]; omega
    apply step (c+x-(c-r)) (by omega) (tailStep p pos (by omega) (by omega) left)
    exact_mod_cast show |x-c| = |c+x-(c-r)-c| + r by simp only [← Int.natCast_natAbs]; omega

end Mass.Rays

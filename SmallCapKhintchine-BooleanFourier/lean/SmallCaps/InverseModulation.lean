import SmallCaps.InverseEdge

noncomputable section
namespace SmallCaps.QI
open Real Finset Filter Topology MeasureTheory
variable {n k j m : ℕ} {x y z t a b r h s u v B c : ℝ} {o : Bool} {d e w : Vec n}

def shifted (d w : Vec n) (t : ℝ) := ∏ i, cos (d i*t+w i)

theorem shifted_cont (d w : Vec n) : Continuous (shifted d w) := by
  unfold shifted
  fun_prop

theorem shifted_zero (d : Vec n) (t : ℝ) : shifted d 0 t = cubeCos d t := by
  simp [shifted,signed_prod]

theorem phase_cost (x y : ℝ) : (sin x)^2 ≤ 2*(sin (x+y))^2 + 2*y^2 := by
  have hh := abs_sin_sub_sin_le x (x+y)
  rw [show x-(x+y) = -y by ring,abs_neg] at hh
  have he := pow_le_pow_left₀ (abs_nonneg _) hh 2
  rw [sq_abs,sq_abs] at he
  linarith only [he,sq_nonneg (sin x-2*sin (x+y))]

theorem shifted_decay (d w : Vec n) (t : ℝ) :
    |shifted d w t| ≤ exp (normSq w/2 - diss d t/4) := by
  rw [shifted,abs_prod]
  apply le_trans (prod_le_prod (fun _ _ => abs_nonneg _) (fun i _ => cos_damped (d i*t+w i)))
  rw [← exp_sum]
  apply exp_le_exp.mpr
  unfold normSq diss
  rw [sum_div,sum_div,← sum_sub_distrib]
  apply sum_le_sum
  intro i _
  unfold damp
  linarith only [phase_cost (d i*t) (w i)]

theorem Row.shifted_rim (H : Row d B) (hw : normSq w ≤ 1) (ht : 1/2 ≤ t) (hu : t ≤ π) :
    |shifted d w t| ≤ 3*env 16384 ((π-t)/B) := by
  apply (shifted_decay d w t).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (show exp 1 ≤ 3 by linarith [exp_one_lt_d9])
    (env_pos _ _).le)
  rw [env,← exp_add]
  exact exp_le_exp.mpr (by linarith only [H.rim ht hu,hw])

theorem Row.rim_decay (H : Row d B) (ht : 1/2 ≤ t) (hu : t ≤ π) :
    |cubeCos d t| ≤ 3*env 16384 ((π-t)/B) := by
  rw [← shifted_zero]
  exact H.shifted_rim (by simp [normSq]) ht hu

theorem Row.shifted_center (H : Row d B) (hw : normSq w ≤ 1) (ht : |t| ≤ 1/2) :
    |shifted d w t| ≤ 3*env 8 (t/B) := by
  apply (shifted_decay d w t).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (show exp 1 ≤ 3 by linarith [exp_one_lt_d9])
    (env_pos _ _).le)
  rw [env,← exp_add]
  exact exp_le_exp.mpr (by linarith only [H.center ht,hw])

theorem env_linear (ha : 0 < a) (hx : 0 ≤ x) :
    x*env a x ≤ (1+2*a+(2*a)^2)*bump x := by
  have _ := hx
  have hh := env_bound ha x (by decide : 0 < 2)
  norm_num at hh
  have he := env_bound ha x (by decide : 0 < 1)
  norm_num at he
  have h0 : env a x ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have hp := env_pos a x
  unfold bump
  rw [mul_one_div,le_div_iff₀ (by positivity)]
  have hl : x ≤ 1+x^2 := by nlinarith [sq_nonneg (x-1)]
  linarith only [hh,he,h0,mul_le_mul_of_nonneg_right hl hp.le,
    mul_le_mul_of_nonneg_right hl (mul_nonneg (sq_nonneg x) hp.le)]

theorem Row.edge_weighted (H : Row d B) (hw : normSq w ≤ 1) (ht : 1/2 ≤ t) (hu : t ≤ π) :
    (π-t)*|shifted d w t| ≤ 4000000000*B*bump ((π-t)/B) := by
  have hp := H.pos
  have hh := env_linear (by norm_num : (0:ℝ) < 16384)
    (div_nonneg (sub_nonneg.mpr hu) hp.le)
  have he := mul_le_mul_of_nonneg_left hh hp.le
  rw [← mul_assoc B, mul_div_cancel₀ _ hp.ne'] at he
  linarith only [he,mul_le_mul_of_nonneg_left (H.shifted_rim hw ht hu) (sub_nonneg.mpr hu),
    mul_pos hp (bump_pos ((π-t)/B))]

end SmallCaps.QI


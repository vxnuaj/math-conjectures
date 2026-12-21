import SmallCaps.TiltTotal

noncomputable section
namespace SmallCaps.Tilt
open Real Finset MeasureTheory
variable {n : ℕ} {a : Vec n} {t v x : ℝ}

open Complex (I)

open Filter Topology

/-! Strict comparison in the frequency domain. Neither integral
includes a normalization by √(2π). -/

def walkIntegral (a : Vec n) (t : ℝ) := ∫ v, (weight t v * psi a t v).re
def normalIntegral (t : ℝ) := ∫ v, (weight t v).re * bell v

theorem walkIntegral_upper (ht : 0 < t) (a : Vec n) : walkIntegral a t ≤ t*π := by
  rw [walkIntegral,← weight_integral ht]
  have h : Integrable (fun v => (weight t v * psi a t v).re) := (tilted_integrable ht a).re
  refine integral_mono h (weight_integrable ht) ?_
  intro v
  apply (Complex.re_le_norm _).trans
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (psi_le _ _ _)

theorem normalIntegral_lower (ht : 0 < t) : (1-3/t^2)*mass0 ≤ normalIntegral t := by
  have h (v : ℝ) : bell v - (3/t^2)*(v^2*bell v) ≤ (weight t v).re * bell v := by
    have h₁ := weight_re ht v
    rw [← div_mul_eq_mul_div] at h₁
    linarith only [mul_le_mul_of_nonneg_right h₁ (bell_pos v).le]
  have h₂ := integral_mono (bell_integrable.sub (bell_sq_integrable.const_mul _))
    (normal_re_integrable ht) h
  simp only [Pi.sub_apply,integral_sub bell_integrable (bell_sq_integrable.const_mul _),
    integral_const_mul,bell_integral,bell_sq_integral] at h₂
  rw [sub_mul,one_mul]
  exact h₂

theorem normalIntegral_lower' (ht : 10 ≤ t) : 97/100*mass0 ≤ normalIntegral t := by
  apply le_trans _ (normalIntegral_lower (by linarith only [ht]))
  apply mul_le_mul_of_nonneg_right _ mass0_pos.le
  have h : 3/t^2 ≤ 3/100 := div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    (by nlinarith only [ht])
  linarith only [h]

theorem contrast_eq (ht : 0 < t) (a : Vec n) :
    (∫ v, contrast a t v) = walkIntegral a t - normalIntegral t := by
  exact integral_sub (show Integrable (fun v => (weight t v * psi a t v).re) from
    (tilted_integrable ht a).re) (normal_re_integrable ht)

theorem low_variance_loss (ha : normSq a = 1) (ht : 10 ≤ t) (hr : lost a t ≤ 1/3) :
    walkIntegral a t < exp (deficit a t) * normalIntegral t := by
  have ht₀ : 0 < t := by linarith only [ht]
  have hd := deficit_pos ha ht₀
  have hh := contrast_integral ha ht hr (contrast_int ht₀ a)
  rw [contrast_eq ht₀] at hh
  have hb : 37/5*lost a t + 8*deficit a t/t^2 < 97/100*deficit a t := by
    field_simp
    linarith only [deficit_bound a t,
      mul_le_mul_of_nonneg_right (show 100 ≤ t^2 by nlinarith only [ht]) hd.le,hd]
  have h₁ := mul_lt_mul_of_pos_right hb mass0_pos
  have h₂ := mul_le_mul_of_nonneg_left (normalIntegral_lower' ht) hd.le
  have h₃ := mul_le_mul_of_nonneg_right (add_one_le_exp (deficit a t))
    ((mul_pos (by norm_num) mass0_pos).le.trans (normalIntegral_lower' ht))
  linarith only [hh,h₁,h₂,h₃]

theorem exp_threshold (ht : 10 ≤ t) : 7/5*t ≤ exp (t^2/36) := by
  have h : 14 ≤ exp (100/36) := by
    rw [show (100/36:ℝ) = ((32:ℕ):ℝ)*(25/288) by norm_num,exp_nat_mul]
    exact (by norm_num : (14:ℝ) ≤ (25/288+1)^32).trans
      (pow_le_pow_left₀ (by norm_num) (add_one_le_exp _) _)
  have h' : t/10 ≤ exp (t^2/36-100/36) := by
    nlinarith only [ht,sq_nonneg (t-10),add_one_le_exp (t^2/36-100/36)]
  have h'' := mul_le_mul h h' (by linarith only [ht]) (exp_pos _).le
  rw [← exp_add,add_sub_cancel] at h''
  linarith only [h'']

theorem high_variance_loss (a : Vec n) (ht : 10 ≤ t) (hr : 1/3 ≤ lost a t) :
    walkIntegral a t < exp (deficit a t) * normalIntegral t := by
  have ht₀ : 0 < t := by linarith only [ht]
  have he : 7/5*t ≤ exp (deficit a t) := by
    apply (exp_threshold ht).trans (exp_le_exp.mpr _)
    linarith only [deficit_bound a t,mul_le_mul_of_nonneg_left hr (sq_nonneg t)]
  have hm : 5/2 ≤ mass0 := by
    apply le_of_sq_le_sq _ mass0_pos.le
    rw [mass0_sq]
    linarith only [pi_gt_d2]
  have h := mul_le_mul he (normalIntegral_lower' ht)
    (mul_nonneg (by norm_num) mass0_pos.le) (exp_pos _).le
  apply (walkIntegral_upper ht₀ a).trans_lt
  apply lt_of_lt_of_le _ h
  linarith only [mul_le_mul_of_nonneg_left hm ht₀.le,
    mul_lt_mul_of_pos_left pi_lt_d2 ht₀,ht₀]

theorem spectral_strict (ha : normSq a = 1) (ht : 10 ≤ t) :
    exp (-deficit a t) * walkIntegral a t < normalIntegral t := by
  rw [exp_neg,inv_mul_lt_iff₀ (exp_pos _)]
  rcases le_total (lost a t) (1/3) with h|h
  · exact low_variance_loss ha ht h
  exact high_variance_loss a ht h

end SmallCaps.Tilt


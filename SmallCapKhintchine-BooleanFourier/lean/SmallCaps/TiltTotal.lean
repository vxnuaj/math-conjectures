import SmallCaps.TiltPeriod

noncomputable section
namespace SmallCaps.Tilt
open Real Finset MeasureTheory
variable {n : ℕ} {a : Vec n} {t v x : ℝ}

open Complex (I)

open Filter Topology

theorem weighted_periods (ht : 0 < t) (a : Vec n) (i : Fin n) {R : ℝ} (hR : 0 ≤ R) :
    (∫ v in -R..R, prob a t i * tailTerm t (lost a t) (a i) v) ≤
      prob a t i * ((48*lost a t/t^2+24*t^2*a i^2/π^2)*mass0) := by
  rw [intervalIntegral.integral_const_mul]
  by_cases hi : a i = 0
  · simp [prob,power,hi]
  have h := tailTerm_integral ht (lost_nonneg a t) (abs_pos.mpr hi) hR
  rw [tailTerm_abs,sq_abs] at h
  exact mul_le_mul_of_nonneg_left h (prob_nonneg _ _ _)

theorem sum_tail (ha : normSq a = 1) (ht : 0 < t) (hr : lost a t ≤ 1/3)
    {R : ℝ} (hR : 0 ≤ R) :
    (∫ v in -R..R, ∑ i, prob a t i * tailTerm t (lost a t) (a i) v) ≤
      (48*lost a t/t^2+36*lost a t/π^2)*mass0 := by
  have h (i : Fin n) : Continuous (fun v => prob a t i * tailTerm t (lost a t) (a i) v) :=
    continuous_const.mul (tailTerm_cont ht _ _)
  rw [intervalIntegral.integral_finsetSum (fun i _ => (h i).intervalIntegrable _ _)]
  apply (sum_le_sum (fun i _ => weighted_periods ht a i hR)).trans
  have he (i : Fin n) : prob a t i * ((48*lost a t/t^2+24*t^2*a i^2/π^2)*mass0) =
      (prob a t i * (48*lost a t/t^2) + (24*t^2/π^2)*(prob a t i*a i^2))*mass0 := by ring
  simp_rw [he]
  rw [← sum_mul,sum_add_distrib,← sum_mul,prob_sum ha hr,one_mul,← mul_sum]
  apply mul_le_mul_of_nonneg_right _ mass0_pos.le
  apply add_le_add_right
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (by linarith only [prob_moment ha hr]) (sq_nonneg _)

theorem tailCost_cont (a : Vec n) (ht : 0 < t) : Continuous (tailCost a t) := by
  unfold tailCost
  apply Continuous.add
  · unfold bell
    fun_prop
  exact continuous_finsetSum _ fun i _ => continuous_const.mul (tailTerm_cont ht _ _)

theorem tail_integral (ha : normSq a = 1) (ht : 10 ≤ t) (hr : lost a t ≤ 1/3)
    {R : ℝ} (hR : 0 ≤ R) :
    (∫ v in -R..R, tailCost a t v) ≤ 43/10*lost a t*mass0 := by
  have ht₀ : 0 < t := by linarith only [ht]
  have hc : Continuous (fun v => ∑ i, prob a t i * tailTerm t (lost a t) (a i) v) :=
    continuous_finsetSum _ fun i _ => continuous_const.mul (tailTerm_cont ht₀ _ _)
  unfold tailCost
  rw [intervalIntegral.integral_add (bell_sq_integrable.const_mul _).intervalIntegrable
    (hc.intervalIntegrable _ _),intervalIntegral.integral_const_mul]
  have hi := full_bound (neg_le_self hR) bell_sq_integrable
    (fun v => mul_nonneg (sq_nonneg _) (bell_pos _).le)
  have h₀ := lost_nonneg a t
  rw [bell_sq_integral] at hi
  apply (add_le_add (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ 6*lost a t/t^2))
    (sum_tail ha ht₀ hr hR)).trans
  rw [← add_mul]
  apply mul_le_mul_of_nonneg_right _ mass0_pos.le
  have h₁ : 54*lost a t/t^2 ≤ 54/100 * lost a t := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left (show 100 ≤ t^2 by nlinarith only [ht]) h₀]
  have h₂ : 36*lost a t/π^2 ≤ 15/4*lost a t := by
    rw [div_le_iff₀ (by positivity)]
    have he := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3.14) pi_gt_d2.le 2
    linarith only [mul_le_mul_of_nonneg_left he h₀,h₀]
  rw [← add_assoc,← add_div,show 6*lost a t+48*lost a t=54*lost a t by ring]
  linarith only [h₁,h₂,h₀]


theorem contrast_integral (ha : normSq a = 1) (ht : 10 ≤ t) (hr : lost a t ≤ 1/3)
    (hi : Integrable (contrast a t)) :
    (∫ v, contrast a t v) ≤ (37/5 * lost a t + 8*deficit a t/t^2)*mass0 := by
  have ht' : 0 < t := by linarith only [ht]
  apply le_of_tendsto (intervalIntegral_tendsto_integral hi
    (tendsto_neg_atTop_atBot (G := ℝ)) tendsto_id)
  filter_upwards [eventually_ge_atTop (0:ℝ)] with R hR
  have hm := (central_integrable a t).intervalIntegrable (a := -R) (b := R)
  have hn := (tailCost_cont a ht').intervalIntegrable (μ := volume) (-R) R
  have hj : IntervalIntegrable (fun z => centralCost a t z + tailCost a t z) volume (-R) R :=
    hm.add hn
  apply (intervalIntegral.integral_mono_on (neg_le_self hR) hi.intervalIntegrable hj
    (fun z _ => contrast_le ha ht hr z)).trans
  rw [intervalIntegral.integral_add hm hn]
  have h := (full_bound (neg_le_self hR) (central_integrable a t)
    (centralCost_nonneg ha ht')).trans (central_integral ht hr)
  exact (add_le_add h (tail_integral ha ht hr hR)).trans (le_of_eq (by ring))

theorem cauchy_integral : (∫ v : ℝ, (1+v^2)⁻¹) = π := by
  have ha := intervalIntegral_tendsto_integral integrable_inv_one_add_sq
    (tendsto_neg_atTop_atBot (G := ℝ)) tendsto_id
  have h₁ := tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds
  have h₂ := (tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp
    (tendsto_neg_atTop_atBot (G := ℝ))
  have h := h₁.sub h₂
  rw [show π/2 - -(π/2) = π by ring] at h
  simp only [integral_inv_one_add_sq] at ha
  exact tendsto_nhds_unique ha h

theorem weight_ratio (ht : 0 < t) :
    (fun v => ‖weight t v‖) = fun v => (1+(v/t)^2)⁻¹ := by
  funext v
  rw [weight_norm,div_pow]
  field_simp

theorem weight_integrable (ht : 0 < t) : Integrable (fun v => ‖weight t v‖) := by
  rw [weight_ratio ht]
  exact integrable_inv_one_add_sq.comp_div ht.ne'

theorem weight_integral (ht : 0 < t) : (∫ v, ‖weight t v‖) = t*π := by
  rw [weight_ratio ht,Measure.integral_comp_div (fun v : ℝ => (1+v^2)⁻¹),
    cauchy_integral,abs_of_pos ht,smul_eq_mul]

theorem psi_cont (a : Vec n) (t : ℝ) : Continuous (psi a t) := by
  unfold psi factor rot
  fun_prop

theorem tilted_integrable (ht : 0 < t) (a : Vec n) :
    Integrable (fun v => weight t v * psi a t v) := by
  apply (weight_integrable ht).mono' (((weight_cont ht).mul (psi_cont a t)).aestronglyMeasurable)
  refine Eventually.of_forall (fun v => ?_)
  rw [Pi.mul_apply,norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (psi_le _ _ _)

theorem normal_integrable (ht : 0 < t) :
    Integrable (fun v => weight t v * (bell v : ℂ)) := by
  have hc : Continuous bell := by unfold bell; fun_prop
  apply (weight_integrable ht).mono'
    (((weight_cont ht).mul (Complex.continuous_ofReal.comp hc)).aestronglyMeasurable)
  refine Eventually.of_forall (fun v => ?_)
  rw [Pi.mul_apply,Function.comp_apply,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (bell_pos _)]
  exact mul_le_of_le_one_right (norm_nonneg _) (bell_le _)

theorem normal_re_integrable (ht : 0 < t) :
    Integrable (fun v => (weight t v).re * bell v) := by
  have h : Integrable (fun v => (weight t v * (bell v : ℂ)).re) := (normal_integrable ht).re
  simpa only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero] using h

theorem contrast_int (ht : 0 < t) (a : Vec n) : Integrable (contrast a t) := by
  have h : Integrable (fun v => (weight t v * psi a t v).re) := (tilted_integrable ht a).re
  exact h.sub (normal_re_integrable ht)

end SmallCaps.Tilt


import SmallCaps.Centered

noncomputable section
namespace SmallCaps.Tilt
open Real Finset MeasureTheory
variable {n : ℕ} {a : Vec n} {t v x b r z : ℝ}


open Filter Topology

theorem normError_tail (ha : normSq a = 1) (ht : 0 < t) (hr : lost a t ≤ 1/3)
    (hv : t^2/6 ≤ lost a t*v^2) : normError a t v ≤ tailCost a t v := by
  have h₁ : 1 ≤ 6*lost a t*v^2/t^2 := by rw [one_le_div (by positivity)]; linarith only [hv]
  have h₂ : tailWeight t (lost a t) v = ‖weight t v‖ := min_eq_left ((weight_le ht v).trans h₁)
  have h₃ : ‖weight t v‖ * ‖psi a t v‖ ≤
      ∑ i, prob a t i * tailTerm t (lost a t) (a i) v := by
    apply le_trans (mul_le_mul_of_nonneg_left (psi_jensen ha hr v) (norm_nonneg _))
    rw [mul_sum]
    exact le_of_eq (sum_congr rfl (fun i _ => by rw [tailTerm,h₂,mul_left_comm]))
  have h₄ := (weight_le ht v).trans h₁
  rw [← div_mul_eq_mul_div] at h₄
  have h := norm_sub_le (psi a t v) (center a t v)
  rw [center_norm] at h
  apply (mul_le_mul_of_nonneg_left h (norm_nonneg (weight t v))).trans
  unfold tailCost
  linarith only [h₃,mul_le_mul_of_nonneg_right h₄ (bell_pos v).le]

theorem quarter_tail_int (ha : normSq a = 1) (ht : 4 ≤ t) (hr : lost a t ≤ 1/3)
    {R : ℝ} (hR : 0 ≤ R) :
    (∫ v in -R..R, tailCost a t v) ≤ 57/8*lost a t*mass0 := by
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
  have h₁ : 54*lost a t/t^2 ≤ 54/16 * lost a t := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left (show 16 ≤ t^2 by nlinarith only [ht]) h₀]
  have h₂ : 36*lost a t/π^2 ≤ 15/4*lost a t := by
    rw [div_le_iff₀ (by positivity)]
    have he := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3.14) pi_gt_d2.le 2
    linarith only [mul_le_mul_of_nonneg_left he h₀,h₀]
  rw [← add_assoc,← add_div,show 6*lost a t+48*lost a t=54*lost a t by ring]
  linarith only [h₁,h₂]

theorem normError_int (ht : 0 < t) (a : Vec n) : Integrable (normError a t) := by
  have hc : Continuous (normError a t) := by
    have hw := weight_cont ht
    have hp := psi_cont a t
    unfold normError center rot bell
    fun_prop
  apply ((weight_integrable ht).const_mul 2).mono' hc.aestronglyMeasurable
  refine Eventually.of_forall fun v => ?_
  rw [Real.norm_eq_abs,abs_of_nonneg (by unfold normError; positivity),normError,mul_comm (2:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply (norm_sub_le _ _).trans
  rw [center_norm]
  linarith only [psi_le a t v,bell_le v]

theorem centered_L1 (ha : normSq a = 1) (ht : 4 ≤ t) (hr : lost a t ≤ 1/3) :
    (∫ v, normError a t v) ≤ 13 * lost a t * mass0 := by
  have ht' : 0 < t := by linarith only [ht]
  have hl := lost_nonneg a t
  have hi := normError_int ht' a
  apply le_of_tendsto (intervalIntegral_tendsto_integral hi
    (tendsto_neg_atTop_atBot (G := ℝ)) tendsto_id)
  filter_upwards [eventually_ge_atTop (0:ℝ)] with R hR
  have hm := (smoothError_int.const_mul (lost a t)).intervalIntegrable (a := -R) (b := R)
  have hn := (tailCost_cont a ht').intervalIntegrable (μ := volume) (-R) R
  have hj : IntervalIntegrable (fun z => lost a t*smoothError z + tailCost a t z) volume (-R) R :=
    hm.add hn
  have hh (v : ℝ) (_ : v ∈ Set.Icc (-R) R) :
      normError a t v ≤ lost a t*smoothError v + tailCost a t v := by
    rcases le_total (lost a t*v^2) (t^2/6) with h|h
    · exact (normError_central ha ht hr h).trans (le_add_of_nonneg_right (tailCost_nonneg _ _ _))
    exact (normError_tail ha ht' hr h).trans
      (le_add_of_nonneg_left (mul_nonneg hl (smoothError_nonneg _)))
  apply (intervalIntegral.integral_mono_on (neg_le_self hR) hi.intervalIntegrable hj hh).trans
  rw [intervalIntegral.integral_add hm hn,intervalIntegral.integral_const_mul]
  have h := (full_bound (neg_le_self hR) smoothError_int smoothError_nonneg).trans
    smoothError_integral
  linarith only [quarter_tail_int ha ht hr hR,mul_le_mul_of_nonneg_left h hl,
    mul_nonneg hl mass0_pos.le]

end SmallCaps.Tilt


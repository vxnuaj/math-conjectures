import SmallCaps.TiltMoments

noncomputable section
namespace SmallCaps.Tilt
open Real Finset MeasureTheory
variable {n : ℕ} {a : Vec n} {t v x : ℝ}

open Complex (I)

variable {b r : ℝ}

/-! Enclose one period at a time. We only integrate over bounded
intervals and use a telescoping majorant for the noncentral periods. -/

def edge (b : ℝ) (k : ℕ) := ((k:ℝ)+1/2)*π/b

theorem edge_pos (hb : 0 < b) (k : ℕ) : 0 < edge b k := by unfold edge; positivity

theorem edge_step (hb : 0 < b) (k : ℕ) : edge b k ≤ edge b (k+1) := by
  unfold edge
  push_cast
  gcongr
  linarith

theorem weight_cont (ht : 0 < t) : Continuous (weight t) := by
  exact (continuous_const.div (show Continuous (ray t) by unfold ray; fun_prop)
    (ray_ne ht)).pow 2

theorem tailTerm_cont (ht : 0 < t) (r b : ℝ) : Continuous (tailTerm t r b) := by
  unfold tailTerm tailWeight periodicLog
  have h := weight_cont ht
  fun_prop

theorem tailTerm_even (t r b v : ℝ) : tailTerm t r b (-v) = tailTerm t r b v := by
  simp [tailTerm,tailWeight,weight_norm,periodicLog]

theorem tailTerm_abs (t r b : ℝ) : tailTerm t r |b| = tailTerm t r b := by
  funext x
  rcases le_total 0 b with h|h
  · rw [abs_of_nonneg h]
  simp [tailTerm,periodicLog,abs_of_nonpos h]

theorem periodicLog_center (hb : 0 < b) (hv : v ∈ Set.Icc (-edge b 0) (edge b 0)) :
    periodicLog b v ≤ -(1/8)*v^2 := by
  have hx : |b*v| ≤ π/2 := by
    rw [abs_mul,abs_of_pos hb,mul_comm,← le_div_iff₀ hb]
    have h := abs_le.mpr hv
    rw [show π/2/b = edge b 0 by unfold edge; push_cast; ring]
    exact h
  have h := pow_le_pow_left₀ (by positivity) (mul_abs_le_abs_sin hx) 2
  rw [mul_pow,div_pow,sq_abs,sq_abs,mul_pow] at h
  have he : (3:ℝ)/8 ≤ 2^2/π^2 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith only [pi_lt_d2,pi_pos]
  unfold periodicLog
  field_simp
  linarith only [h,mul_le_mul_of_nonneg_right he (sq_nonneg (b*v))]

theorem periodicLog_shift (hb : 0 < b) (k : ℕ) (v : ℝ) :
    periodicLog b (v+k*π/b) = periodicLog b v := by
  unfold periodicLog
  rw [mul_add,mul_div_cancel₀ _ hb.ne',sin_add_nat_mul_pi,mul_pow,← pow_mul,
    mul_comm (k:ℕ) 2,pow_mul]
  norm_num

theorem central_period (ht : 0 < t) (hr : 0 ≤ r) (hb : 0 < b) :
    (∫ v in -edge b 0..edge b 0, tailTerm t r b v) ≤
      (48*r/t^2)*mass0 := by
  let M := 6*r/t^2
  have hm : 0 ≤ M := by unfold M; positivity
  have hv (v : ℝ) (h : v ∈ Set.Icc (-edge b 0) (edge b 0)) :
      tailTerm t r b v ≤ M * gm 2 (1/8) v := by
    rw [gm,← mul_assoc]
    have h₁ : tailWeight t r v ≤ M*v^2 := by
      unfold tailWeight M
      rw [div_mul_eq_mul_div]
      exact min_le_right _ _
    exact mul_le_mul h₁ (exp_le_exp.mpr (periodicLog_center hb h))
      (exp_pos _).le (by positivity)
  have h := neg_le_self (edge_pos hb 0).le
  apply (intervalIntegral.integral_mono_on h ((tailTerm_cont ht _ _).intervalIntegrable _ _)
    (Continuous.intervalIntegrable (by unfold gm; fun_prop) _ _) hv).trans
  rw [intervalIntegral.integral_const_mul]
  have hi := full_bound h (gm_integrable (by norm_num : (0:ℝ)<1/8) 2)
    (by intro v; unfold gm; positivity)
  rw [wide_moment] at hi
  apply (mul_le_mul_of_nonneg_left hi hm).trans
  unfold M
  exact le_of_eq (by ring)

theorem side_period_weight (ht : 0 < t) (hb : 0 < b) (r : ℝ) (k : ℕ)
    (hv : edge b k ≤ v) :
    tailWeight t r v ≤ 3*t^2*b^2/π^2 * (1/((k:ℝ)+1/2)-1/(k+1+1/2)) := by
  have hk := edge_pos hb k
  have hw : ‖weight t v‖ * (edge b k)^2 ≤ t^2 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hk.le hv 2) (norm_nonneg _)).trans
      (weight_bound ht v)
  apply (min_le_left _ _).trans
  apply ((le_div_iff₀ (sq_pos_of_pos hk)).mpr hw).trans
  unfold edge
  field_simp
  rw [← sub_nonneg]
  ring_nf
  positivity


theorem side_period (ht : 0 < t) (hb : 0 < b) (r : ℝ) (k : ℕ) :
    (∫ v in edge b k..edge b (k+1), tailTerm t r b v) ≤
      3*t^2*b^2/π^2 * (1/((k:ℝ)+1/2)-1/(k+1+1/2)) * (2*mass0) := by
  let z := ((k+1:ℕ):ℝ)*π/b
  let M := 3*t^2*b^2/π^2 * (1/((k:ℝ)+1/2)-1/(k+1+1/2))
  have hm : 0 ≤ M := by
    unfold M
    apply mul_nonneg (by positivity)
    exact sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) (by linarith))
  have hl : -edge b 0 + z = edge b k := by unfold edge z; push_cast; ring
  have hu : edge b 0 + z = edge b (k+1) := by unfold edge z; push_cast; ring
  have hv (v : ℝ) (h : v ∈ Set.Icc (-edge b 0) (edge b 0)) :
      tailTerm t r b (v+z) ≤ M * exp (-(1/8)*v^2) := by
    have hz : edge b k ≤ v+z := hl.ge.trans (add_le_add_left h.1 _)
    rw [tailTerm,show periodicLog b (v+z) = _ from periodicLog_shift hb (k+1) v]
    exact mul_le_mul (side_period_weight ht hb r k hz) (exp_le_exp.mpr (periodicLog_center hb h))
      (exp_pos _).le hm
  rw [← hl,← hu,← intervalIntegral.integral_comp_add_right]
  have h := neg_le_self (edge_pos hb 0).le
  have hc := tailTerm_cont ht r b
  apply (intervalIntegral.integral_mono_on h (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _) hv).trans
  rw [intervalIntegral.integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ hm
  rw [← wide_integral]
  exact full_bound h (integrable_exp_neg_mul_sq (by norm_num : (0:ℝ)<1/8))
    (fun _ => (exp_pos _).le)

theorem periods (ht : 0 < t) (hr : 0 ≤ r) (hb : 0 < b) (k : ℕ) :
    (∫ v in -edge b k..edge b k, tailTerm t r b v) ≤
      (48*r/t^2+12*t^2*b^2/π^2*(2-1/((k:ℝ)+1/2)))*mass0 := by
  induction k with
  | zero => simpa only [Nat.cast_zero,zero_add,show (2:ℝ)-1/(1/2)=0 by norm_num,
        mul_zero,add_zero] using central_period ht hr hb
  | succ k ih =>
    let f := tailTerm t r b
    have hi (x y : ℝ) : IntervalIntegrable f volume x y :=
      (tailTerm_cont ht _ _).intervalIntegrable _ _
    have he : (∫ v in -edge b (k+1)..-edge b k, f v) =
        ∫ v in edge b k..edge b (k+1), f v := by
      rw [← intervalIntegral.integral_comp_neg]
      simp only [f,tailTerm_even]
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi _ (-edge b k)) (hi _ _),
      ← intervalIntegral.integral_add_adjacent_intervals (hi (-edge b k) (edge b k)) (hi _ _),he]
    unfold f
    push_cast
    have hh := side_period ht hb r k
    exact (add_le_add hh (add_le_add ih hh)).trans (le_of_eq (by ring))

theorem tailTerm_integral (ht : 0 < t) (hr : 0 ≤ r) (hb : 0 < b) {R : ℝ} (hR : 0 ≤ R) :
    (∫ v in -R..R, tailTerm t r b v) ≤
      (48*r/t^2+24*t^2*b^2/π^2)*mass0 := by
  obtain ⟨k,hk⟩ := exists_nat_gt (R*b/π)
  have he : R ≤ edge b k := by
    unfold edge
    rw [le_div_iff₀ hb]
    linarith only [(div_lt_iff₀ pi_pos).mp hk,pi_pos]
  have h := intervalIntegral.integral_mono_interval (μ := volume) (neg_le_neg he) (neg_le_self hR) he
    (Filter.Eventually.of_forall (tailTerm_nonneg hr t b))
    ((tailTerm_cont ht r b).intervalIntegrable _ _)
  apply (h.trans (periods ht hr hb k)).trans
  apply mul_le_mul_of_nonneg_right _ mass0_pos.le
  gcongr
  rw [show 24*t^2*b^2/π^2 = 12*t^2*b^2/π^2*2 by ring]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity)

end SmallCaps.Tilt


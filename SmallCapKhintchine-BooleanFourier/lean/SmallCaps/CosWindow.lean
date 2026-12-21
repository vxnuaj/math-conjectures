import SmallCaps.MajorGap

noncomputable section
namespace SmallCaps
open Real MeasureTheory Set
variable {n k : ℕ} {a : Vec n} {B δ t : ℝ}

/-! The compactly supported test is cos(5t) between its first two zeros. -/

def rim := π/10

theorem rim_pos : 0 < rim := by unfold rim; positivity

theorem rim_eq : 5*rim = π/2 := by unfold rim; ring

theorem window_nonneg (ht : t ∈ Icc (-rim) rim) : 0 ≤ cos (5*t) := by
  apply cos_nonneg_of_mem_Icc
  obtain ⟨hl,hu⟩ := ht
  exact ⟨by linarith [rim_eq],by linarith [rim_eq]⟩

def windowTransform (y : ℝ) := ∫ t in -rim..rim, cos (5*t)*cos (y*t)

theorem windowTransform_eq (y : ℝ) :
    (25-y^2)*windowTransform y = 10*cos (y*rim) := by
  let F (t : ℝ) := 5*sin (5*t)*cos (y*t) - y*cos (5*t)*sin (y*t)
  have hd (t : ℝ) : HasDerivAt F ((25-y^2)*(cos (5*t)*cos (y*t))) t := by
    have h := (hasDerivAt_id' t).const_mul 5
    have g := (hasDerivAt_id' t).const_mul y
    convert ((h.sin.const_mul 5).fun_mul g.cos).fun_sub
      ((h.cos.const_mul y).fun_mul g.sin) using 1 <;> try rfl
    ring
  rw [windowTransform,← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp [F,rim_eq]
  ring

theorem windowTransform_le (y : ℝ) : windowTransform y ≤ 2/5 := by
  have h : windowTransform y ≤ windowTransform 0 := by
    apply intervalIntegral.integral_mono_on (neg_le_self rim_pos.le)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    intro t ht
    simp only [zero_mul,cos_zero,mul_one]
    exact mul_le_of_le_one_right (window_nonneg ht) (cos_le_one _)
  have h₀ := windowTransform_eq 0
  norm_num at h₀
  linarith only [h,h₀]

theorem windowTransform_weight (y : ℝ) : windowTransform y * (1+|y|)^2 ≤ 27 := by
  rcases le_or_gt |y| 7 with hy|hy
  · have h := mul_le_mul (windowTransform_le y)
      (pow_le_pow_left₀ (by positivity) (add_le_add_right hy 1) 2)
      (sq_nonneg _) (by norm_num)
    linarith only [h]
  by_cases h : 0 ≤ windowTransform y
  · have h₀ : 10*(1+|y|)^2 ≤ 27*(y^2-25) := by
      nlinarith [sq_abs y,sq_nonneg (|y|-7)]
    have h₁ : windowTransform y*(y^2-25) ≤ 10 := by
      linarith only [windowTransform_eq y,neg_one_le_cos (y*rim)]
    linarith only [mul_le_mul_of_nonneg_left h₀ h,h₁]
  exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) (sq_nonneg _)).trans (by norm_num)

theorem windowTransform_major (y : ℝ) :
    windowTransform y * (1+cos (π*y)) ≤ 405 * (oddMajor y - |y|) := by
  have hc : 0 ≤ 1+cos (π*y) := by linarith [neg_one_le_cos (π*y)]
  have hp : π^2 ≤ 10 := by nlinarith only [pi_lt_d2,pi_pos]
  have hv : 27 ≤ 405 * (2/(3*π^2)) := by
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    linarith only [hp]
  apply le_trans _ (mul_le_mul_of_nonneg_left (oddMajor_bound y) (by norm_num : (0:ℝ) ≤ 405))
  rw [← mul_div_assoc,← mul_assoc,le_div_iff₀ (by positivity),mul_right_comm]
  exact mul_le_mul_of_nonneg_right ((windowTransform_weight y).trans hv) hc

def windowIntegral (a : Vec n) (s : ℝ) :=
  ∫ t in -rim..rim, cos (5*t)*cubeCos a (s+t)

theorem window_cos_eq (s y : ℝ) :
    (∫ t in -rim..rim, cos (5*t)*cos (y*(s+t))) = windowTransform y * cos (s*y) := by
  let f (t : ℝ) := cos (5*t)*cos (y*(s+t))
  have hf : Continuous f := by unfold f; fun_prop
  have he : (∫ t in -rim..rim, f (-t)) = ∫ t in -rim..rim, f t := by
    rw [intervalIntegral.integral_comp_neg,neg_neg]
  have h (t : ℝ) : f t + f (-t) = 2*(cos (5*t)*cos (y*t)*cos (s*y)) := by
    unfold f
    rw [mul_neg,cos_neg,mul_add,mul_add,cos_add,cos_add,
      mul_neg,cos_neg,sin_neg,mul_comm s y]
    ring
  have h' := intervalIntegral.integral_add (μ := volume) (hf.intervalIntegrable (-rim) rim)
    (hf.comp continuous_neg |>.intervalIntegrable (-rim) rim)
  change (∫ t in -rim..rim, f t + f (-t)) =
    (∫ t in -rim..rim, f t) + (∫ t in -rim..rim, f (-t)) at h'
  simp_rw [h] at h'
  rw [he,intervalIntegral.integral_const_mul,intervalIntegral.integral_mul_const] at h'
  change (∫ t in -rim..rim, f t) = _
  unfold windowTransform
  linarith only [h']


theorem windowIntegral_eq (a : Vec n) (s : ℝ) :
    windowIntegral a s = E (fun x => windowTransform (lin a x) * cos (s*lin a x)) := by
  unfold windowIntegral cubeCos
  simp_rw [← E_mul]
  rw [interval_E (fun x t => cos (5*t)*cos (lin a x*(s+t)))
    (fun x => Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp_rw [window_cos_eq]

theorem windowIntegral_test (a : Vec n) :
    windowIntegral a 0 + windowIntegral a π ≤ 405 * (majorMean a - moment a) := by
  rw [windowIntegral_eq,windowIntegral_eq,← E_add,majorMean,moment,← E_sub,← E_mul]
  apply E_le
  intro x
  rw [zero_mul,cos_zero,← mul_add]
  exact windowTransform_major _

theorem windowIntegral_gap (ha : normSq a = 1) (hc : cap a B) (hb : B^2 ≤ δ)
    (hu : δ ≤ 1/4) (hv : (1-δ)*B^2 ≤ normalizedError (moment a)) :
    windowIntegral (capScale a B) 0 + windowIntegral (capScale a B) π ≤
      π * √(2/π)*B*(304*δ) := by
  have hB := cap_positive ha hc
  have hδ := (sq_nonneg B).trans hb
  apply (windowIntegral_test _).trans
  apply (mul_le_mul_of_nonneg_left (majorMean_gap ha hc hb hu hv) (by norm_num : (0:ℝ) ≤ 405)).trans
  linarith only [mul_le_mul_of_nonneg_right pi_gt_three.le
    (show 0 ≤ √(2/π)*B*δ by positivity),show 0 ≤ √(2/π)*B*δ by positivity]

end SmallCaps


import SmallCaps.SaddleError

noncomputable section
namespace SmallCaps.Tilt
open Real Finset MeasureTheory
variable {n : ℕ} {a : Vec n} {t v x b r z : ℝ}

open Complex (I)
open Filter Topology ProbabilityTheory

/-! Gaussian and discrete inversion with a tilt different from the strike. -/

def strike (t : ℝ) := t - 2/t
def scaleAt (t : ℝ) := 2*π*t^2 * exp (t^2/2-2)
def normalAt (t : ℝ) := ∫ v, (adjusted t v).re * bell v
def walkAt (a : Vec n) (t : ℝ) := ∫ v, (adjusted t v * psi a t v).re

theorem scaleAt_pos (ht : 0 < t) : 0 < scaleAt t := by unfold scaleAt; positivity

theorem adjusted_cont (ht : 0 < t) : Continuous (adjusted t) := by
  have h := weight_cont ht
  unfold adjusted rot
  fun_prop

theorem adjusted_int (ht : 0 < t) (a : Vec n) :
    Integrable (fun v => adjusted t v * psi a t v) := by
  have h := (adjusted_cont ht).mul (psi_cont a t)
  apply (weight_integrable ht).mono' h.aestronglyMeasurable
  exact Eventually.of_forall fun v => by
    rw [Pi.mul_apply,norm_mul,adjusted_norm]
    exact mul_le_of_le_one_right (norm_nonneg _) (psi_le _ _ _)

theorem normalAt_int (ht : 0 < t) : Integrable (fun v => adjusted t v * (bell v:ℂ)) := by
  have h : Continuous (fun v => adjusted t v * (bell v:ℂ)) := by
    have hw := adjusted_cont ht
    unfold bell
    fun_prop
  apply (weight_integrable ht).mono' h.aestronglyMeasurable
  exact Eventually.of_forall fun v => by
    rw [norm_mul,adjusted_norm,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (bell_pos v)]
    exact mul_le_of_le_one_right (norm_nonneg _) (bell_le _)

theorem normalAt_re_int (ht : 0 < t) : Integrable (fun v => (adjusted t v).re * bell v) := by
  have h : Integrable (fun v => (adjusted t v * (bell v:ℂ)).re) := (normalAt_int ht).re
  simpa only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero] using h

theorem adjusted_rotation (t x v : ℝ) :
    adjusted t v * rot (v*x) = weight t v * rot (v*(x+2/t)) := by
  rw [adjusted,mul_assoc,← rot_add,show 2*v/t + v*x = v*(x+2/t) by ring]

theorem adjusted_fubini (ht : 0 < t) :
    (∫ v, adjusted t v * (bell v : ℂ)) =
      ∫ x, ((2*π:ℝ):ℂ) * ramp t (x+2/t) ∂gaussianReal 0 1 := by
  let f (v x : ℝ) := adjusted t v * rot (v*x)
  have hc : Continuous (Function.uncurry f) := by
    unfold Function.uncurry f rot
    have h := adjusted_cont ht
    fun_prop
  have hi : Integrable (Function.uncurry f) (volume.prod (gaussianReal 0 1)) := by
    apply ((weight_integrable ht).comp_fst _).mono' hc.aestronglyMeasurable
    exact Eventually.of_forall fun p => by simp [Function.uncurry,f,rot_norm,adjusted_norm]
  have e := integral_integral_swap hi
  simp only [f,integral_const_mul,normal_transform] at e
  simp_rw [adjusted_rotation,ramp_inverse ht] at e
  exact e

theorem adjusted_shift (ht : 0 < t) (x : ℝ) :
    gaussianPDFReal 0 1 x * (2*π*(t^2 * (max (x+2/t) 0 * exp (-(t*(x+2/t)))))) =
      scaleAt t * (max (x+t-strike t) 0 * φ (x+t)) := by
  have h : gaussianPDFReal 0 1 x = φ x := by
    simp [φ,gaussianPDFReal,div_eq_mul_inv,mul_comm,mul_left_comm]
  have he : exp (-(t*(x+2/t))) * exp (-(x^2)/2) =
      exp (t^2/2-2)*exp (-((x+t)^2)/2) := by
    rw [← exp_add,← exp_add]
    congr 1
    field_simp
    ring
  rw [h,show x+t-strike t = x+2/t by unfold strike; ring,scaleAt,φ,φ]
  linear_combination (norm := ring) (2*π*t^2*max (x+2/t) 0/√(2*π))*he

theorem adjusted_normal (ht : 0 < t) :
    normalAt t = scaleAt t * gaussian (fun z => max (z-strike t) 0) := by
  let f := fun x => max (x-strike t) 0 * φ x
  have h (x : ℝ) : gaussianPDFReal 0 1 x • (((2*π:ℝ):ℂ) * ramp t (x+2/t)) =
      (↑(scaleAt t*f (x+t)) : ℂ) := by
    rw [ramp_real,Complex.real_smul,← Complex.ofReal_mul,← Complex.ofReal_mul,adjusted_shift ht]
  have he : (∫ v, (adjusted t v * ↑(bell v)).re) =
      (∫ v, adjusted t v * ↑(bell v)).re := integral_re (normalAt_int ht)
  rw [adjusted_fubini ht,integral_gaussianReal_eq_integral_smul one_ne_zero] at he
  simp_rw [h] at he
  rw [integral_complex_ofReal,integral_const_mul,integral_add_right_eq_self f,
    Complex.ofReal_re] at he
  simpa only [normalAt,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,sub_zero,f,gaussian] using he

def adjustedSample (t y v : ℝ) := rot (2*v/t) * sample t y v

theorem adjusted_sample_eq (t y v : ℝ) :
    adjustedSample t y v = (↑(exp (t*y-t^2/2)) : ℂ) * (weight t v * rot (v*(y-strike t))) := by
  rw [adjustedSample,sample,show v*(y-strike t) = 2*v/t+v*(y-t) by unfold strike; ring,rot_add]
  ring

theorem adjusted_sample_int (ht : 0 < t) (y : ℝ) : Integrable (adjustedSample t y) := by
  simp_rw [show adjustedSample t y = _ from funext (adjusted_sample_eq t y)]
  exact (weight_rot_int ht (y-strike t)).const_mul _

theorem adjusted_sample_integral (ht : 0 < t) (y : ℝ) :
    (∫ v, adjustedSample t y v) = ↑(scaleAt t * max (y-strike t) 0) := by
  simp_rw [adjusted_sample_eq]
  rw [integral_const_mul,ramp_inverse ht,ramp_real,← Complex.ofReal_mul,← Complex.ofReal_mul]
  congr 1
  have he : exp (t*y-t^2/2) * exp (-(t*(y-strike t))) = exp (t^2/2-2) := by
    rw [← exp_add]
    congr 1
    unfold strike
    field_simp
    ring
  unfold scaleAt
  rw [← he]
  ring

theorem adjusted_sum (ha : normSq a = 1) (t v : ℝ) :
    (∑ x, adjustedSample t (lin a x) v) =
    (2:ℂ)^n * ↑(exp (-deficit a t)) * (adjusted t v * psi a t v) := by
  simp only [adjustedSample,← mul_sum,sample_sum ha,adjusted]
  ring

theorem adjusted_cube (ha : normSq a = 1) (ht : 0 < t) :
    exp (-deficit a t) * walkAt a t =
      scaleAt t * E (fun x => max (lin a x-strike t) 0) := by
  have hi := integral_finsetSum (μ := volume) (s := univ) (fun x _ =>
    adjusted_sample_int ht (lin a x))
  simp_rw [adjusted_sum ha,integral_const_mul,adjusted_sample_integral ht] at hi
  rw [← Complex.ofReal_sum,← mul_sum] at hi
  have h := congrArg Complex.re hi
  rw [← Complex.ofReal_ofNat (n := 2),← Complex.ofReal_pow,← Complex.ofReal_mul,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.ofReal_re] at h
  have h₁ : walkAt a t = (∫ v, adjusted t v * psi a t v).re :=
    integral_re (adjusted_int ht a)
  rw [h₁,E,← mul_div_assoc,eq_div_iff (by positivity)]
  linarith only [h]

end SmallCaps.Tilt

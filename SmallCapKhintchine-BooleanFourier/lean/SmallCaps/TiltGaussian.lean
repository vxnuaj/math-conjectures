import SmallCaps.TiltKernel

noncomputable section
namespace SmallCaps.Tilt
open Real Finset MeasureTheory
variable {n : ℕ} {a : Vec n} {t v x : ℝ}

open Complex (I)

open Filter Topology

open ProbabilityTheory

/-! Gaussian side of the positive-part identity. -/

def scale (t : ℝ) := 2*π * t^2 * exp (t^2/2)
theorem scale_pos (ht : 0 < t) : 0 < scale t := by unfold scale; positivity

theorem normal_transform (v : ℝ) :
    (∫ x, rot (v*x) ∂gaussianReal 0 1) = ↑(bell v) := by
  simp only [rot,Complex.ofReal_mul,← charFun_apply_real,charFun_gaussianReal,bell]
  push_cast
  congr 1
  norm_num

theorem gaussian_fubini (ht : 0 < t) :
    (∫ v, weight t v * (bell v : ℂ)) =
      ∫ x, ((2*π:ℝ):ℂ) * ramp t x ∂gaussianReal 0 1 := by
  let f (v x : ℝ) := weight t v * rot (v*x)
  have hc : Continuous (Function.uncurry f) := by
    unfold Function.uncurry f rot
    have h := weight_cont ht
    fun_prop
  have hi : Integrable (Function.uncurry f) (volume.prod (gaussianReal 0 1)) := by
    apply ((weight_integrable ht).comp_fst _).mono' hc.aestronglyMeasurable
    exact Eventually.of_forall fun p => by simp [Function.uncurry,f,rot_norm]
  have e := integral_integral_swap hi
  simp only [f,integral_const_mul,normal_transform,ramp_inverse ht] at e
  rw [integral_const_mul (μ := gaussianReal 0 1)]
  exact e

theorem ramp_real (t x : ℝ) :
    ramp t x = ↑(t^2 * (max x 0 * exp (-(t*x)))) := by
  unfold ramp
  push_cast
  rw [neg_mul]

theorem normal_shift (t x : ℝ) :
    gaussianPDFReal 0 1 x * (2*π*(t^2 * (max x 0 * exp (-(t*x))))) =
      scale t * (max (x+t-t) 0 * φ (x+t)) := by
  have h : gaussianPDFReal 0 1 x = φ x := by
    simp [φ,gaussianPDFReal,div_eq_mul_inv,mul_comm,mul_left_comm]
  have he : exp (-(t*x)) * exp (-(x^2)/2) =
      exp (t^2/2)*exp (-((x+t)^2)/2) := by rw [← exp_add,← exp_add]; congr 1; ring
  rw [h,add_sub_cancel_right,scale,φ,φ]
  linear_combination (norm := ring) (2*π*t^2*max x 0/√(2*π))*he

theorem normal_complex (ht : 0 < t) :
    (∫ v, weight t v * (bell v : ℂ)) =
      ↑(scale t * gaussian (fun z => max (z-t) 0)) := by
  let f := fun x => max (x-t) 0 * φ x
  have h (x : ℝ) : gaussianPDFReal 0 1 x • (((2*π:ℝ):ℂ) * ramp t x) =
      (↑(scale t*f (x+t)) : ℂ) := by
    rw [ramp_real,Complex.real_smul,← Complex.ofReal_mul,← Complex.ofReal_mul,normal_shift]
  rw [gaussian_fubini ht,integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp_rw [h]
  rw [integral_complex_ofReal,integral_const_mul,integral_add_right_eq_self f]
  rfl

theorem normal_identity (ht : 0 < t) :
    normalIntegral t = scale t * gaussian (fun z => max (z-t) 0) := by
  have h : (∫ v, (weight t v * ↑(bell v)).re) =
      (∫ v, weight t v * ↑(bell v)).re := integral_re (normal_integrable ht)
  rw [normal_complex ht,Complex.ofReal_re] at h
  simpa only [normalIntegral,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,sub_zero] using h

end SmallCaps.Tilt


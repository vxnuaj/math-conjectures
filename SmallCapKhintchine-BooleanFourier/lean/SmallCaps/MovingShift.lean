import SmallCaps.CenteredIntegral

noncomputable section
namespace SmallCaps.Tilt
open Real Finset MeasureTheory
variable {n : ℕ} {a : Vec n} {t v x b r z : ℝ}


/-! Arbitrary exponential tilt t, evaluated at the shift t − z/t. -/

def call (a : Vec n) (x : ℝ) := E (fun y => max (lin a y-x) 0)
def normalCall (x : ℝ) := gaussian (fun y => max (y-x) 0)
def moved (t z v : ℝ) := weight t v * rot (z*v/t)
def movedIntegral (a : Vec n) (t z : ℝ) := ∫ v, (moved t z v * psi a t v).re
def movedSample (t z y v : ℝ) := rot (z*v/t) * sample t y v

theorem call_nonneg (a : Vec n) (x : ℝ) : 0 ≤ call a x := by unfold call E; positivity

theorem moved_norm (t z v : ℝ) : ‖moved t z v‖ = ‖weight t v‖ := by
  rw [moved,norm_mul,rot_norm,mul_one]

theorem moved_int (ht : 0 < t) (a : Vec n) (z : ℝ) :
    Integrable (fun v => moved t z v * psi a t v) := by
  have h : Continuous (fun v => moved t z v * psi a t v) := by
    have hp := psi_cont a t
    have hw := weight_cont ht
    unfold moved rot
    fun_prop
  apply (weight_integrable ht).mono' h.aestronglyMeasurable
  exact Filter.Eventually.of_forall fun v => by
    rw [norm_mul,moved_norm]
    exact mul_le_of_le_one_right (norm_nonneg _) (psi_le _ _ _)

theorem moved_sample_eq (t z y v : ℝ) :
    movedSample t z y v = (↑(exp (t*y-t^2/2)) : ℂ) *
      (weight t v * rot (v*(y-(t-z/t)))) := by
  rw [movedSample,sample,show v*(y-(t-z/t)) = z*v/t+v*(y-t) by ring,rot_add]
  ring

theorem moved_sample_int (ht : 0 < t) (z y : ℝ) : Integrable (movedSample t z y) := by
  simp_rw [show movedSample t z y = _ from funext (moved_sample_eq t z y)]
  exact (weight_rot_int ht (y-(t-z/t))).const_mul _

theorem moved_sample_integral (ht : 0 < t) (z y : ℝ) :
    (∫ v, movedSample t z y v) = ↑(scale t * exp (-z) * max (y-(t-z/t)) 0) := by
  simp_rw [moved_sample_eq]
  rw [integral_const_mul,ramp_inverse ht,ramp_real,← Complex.ofReal_mul,← Complex.ofReal_mul]
  congr 1
  have he : exp (t*y-t^2/2) * exp (-(t*(y-(t-z/t)))) = exp (t^2/2) * exp (-z) := by
    rw [← exp_add,← exp_add]
    congr 1
    field_simp
    ring
  unfold scale
  rw [mul_assoc _ (exp _) (exp _),← he]
  ring

theorem moved_sum (ha : normSq a = 1) (t z v : ℝ) :
    (∑ x, movedSample t z (lin a x) v) =
    (2:ℂ)^n * ↑(exp (-deficit a t)) * (moved t z v * psi a t v) := by
  simp only [movedSample,← mul_sum,sample_sum ha,moved]
  ring

theorem moved_cube (ha : normSq a = 1) (ht : 0 < t) (z : ℝ) :
    scale t * call a (t-z/t) = exp (z-deficit a t) * movedIntegral a t z := by
  have hi := integral_finsetSum (μ := volume) (s := univ) (fun x _ =>
    moved_sample_int ht z (lin a x))
  simp_rw [moved_sum ha,integral_const_mul,moved_sample_integral ht] at hi
  rw [← Complex.ofReal_sum,← mul_sum] at hi
  have h := congrArg Complex.re hi
  rw [← Complex.ofReal_ofNat (n := 2),← Complex.ofReal_pow,← Complex.ofReal_mul,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.ofReal_re] at h
  have h₁ : movedIntegral a t z = (∫ v, moved t z v * psi a t v).re :=
    integral_re (moved_int ht a z)
  rw [h₁,call,E,← mul_div_assoc,div_eq_iff (by positivity)]
  apply mul_left_cancel₀ (exp_pos (-z)).ne'
  rw [← mul_assoc (exp (-z)) _ ((2:ℝ)^n),← mul_assoc (exp (-z)) (exp (z-deficit a t)),
    ← exp_add,show -z+(z-deficit a t) = -deficit a t by ring]
  linarith only [h]

theorem moved_upper (ht : 0 < t) (a : Vec n) (z : ℝ) :
    movedIntegral a t z ≤ 63/50*t*mass0 := by
  have h := integral_mono (moved_int ht a z).re (weight_integrable ht) fun v => by
    apply (Complex.re_le_norm _).trans
    rw [norm_mul,moved_norm]
    exact mul_le_of_le_one_right (norm_nonneg _) (psi_le _ _ _)
  rw [weight_integral ht] at h
  have hp : 5/2 ≤ mass0 := by
    apply le_of_sq_le_sq _ mass0_pos.le
    rw [mass0_sq]
    linarith only [pi_gt_d2]
  apply h.trans
  linarith only [mul_le_mul_of_nonneg_left hp ht.le,
    mul_lt_mul_of_pos_left pi_lt_d2 ht]

end SmallCaps.Tilt


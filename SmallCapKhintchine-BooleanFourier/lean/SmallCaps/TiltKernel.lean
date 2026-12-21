import SmallCaps.TiltStrict
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

noncomputable section
namespace SmallCaps.Tilt
open Real Finset MeasureTheory
variable {n : ℕ} {a : Vec n} {t v x : ℝ}

open Complex (I)

open Filter Topology

open scoped FourierTransform

/-! Fourier transform of t² x₊ exp(−t x). A factor 2π is
needed on converting Mathlib frequencies to angular frequencies. -/

theorem expLinear_integrable {z : ℂ} (hz : z.re < 0) :
    IntegrableOn (fun x : ℝ => (x:ℂ)*Complex.exp (z*x)) (Set.Ioi 0) := by
  have h : IntegrableOn (fun x : ℝ => x * exp (z.re*x)) (Set.Ioi 0) := by
    simpa only [rpow_one,neg_neg] using integrableOn_rpow_mul_exp_neg_mul_rpow
      (show (-1:ℝ)<1 by norm_num) le_rfl (neg_pos.mpr hz)
  apply (integrable_norm_iff (Continuous.aestronglyMeasurable (by fun_prop))).mp
  apply h.congr_fun _ measurableSet_Ioi
  intro x hx
  have hp := Set.mem_Ioi.mp hx
  simp [Complex.norm_exp,Real.norm_eq_abs,abs_of_pos hp]

theorem expLinear_limit {z : ℂ} (hz : z.re < 0) :
    Tendsto (fun x : ℝ => (x:ℂ)*Complex.exp (z*x)) atTop (𝓝 0) := by
  have h₁ := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
    (tendsto_id.const_mul_atTop (neg_pos.mpr hz))
  have h := h₁.div_const (-z.re)
  rw [zero_div] at h
  apply tendsto_zero_iff_norm_tendsto_zero.mpr (h.congr' _)
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  simp [Complex.norm_exp,abs_of_pos hx,Real.norm_eq_abs]
  field_simp [hz.ne]

theorem expLinear_integral {z : ℂ} (hz : z.re < 0) :
    (∫ x : ℝ in Set.Ioi 0, (x:ℂ)*Complex.exp (z*x)) = 1/z^2 := by
  have hne : z ≠ 0 := fun h => by simp [h] at hz
  let u : ℝ → ℂ := Complex.ofReal
  let g := fun x : ℝ => Complex.exp (z*x)
  have hu (x : ℝ) : HasDerivAt u 1 x := by simpa [u] using (hasDerivAt_id' x).ofReal_comp
  have hg (x : ℝ) : HasDerivAt g (z*g x) x := by
    convert ((hu x).const_mul z).cexp using 1
    unfold g u
    ring
  have hi : IntegrableOn (u * (fun x => z*g x)) (Set.Ioi 0) := by
    rw [show u * (fun x => z*g x) = fun x : ℝ => z*((x:ℂ)*Complex.exp (z*x)) by
      funext x; simp only [Pi.mul_apply,u,g]; ring]
    exact (expLinear_integrable hz).const_mul _
  have hj : IntegrableOn ((fun _ : ℝ => (1:ℂ)) * g) (Set.Ioi 0) := by
    simpa only [Pi.mul_def,one_mul] using integrableOn_exp_mul_complex_Ioi hz 0
  have h₀ : Tendsto (u*g) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have h : Continuous (u*g) := by unfold u g; fun_prop
    simpa [u,g] using (h.continuousAt (x := 0)).continuousWithinAt (s := Set.Ioi 0) |>.tendsto
  have h := integral_Ioi_mul_deriv_eq_deriv_mul
    (u' := fun _ => 1) (v' := fun x => z*g x)
    (fun x _ => hu x) (fun x _ => hg x) hi hj h₀ (expLinear_limit hz)
  have he (x : ℝ) : u x*(z*g x) = z*((x:ℂ)*Complex.exp (z*x)) := by unfold u g; ring
  simp_rw [he,one_mul] at h
  unfold g at h
  rw [integral_const_mul,integral_exp_mul_complex_Ioi hz] at h
  simp only [Complex.ofReal_zero,mul_zero,Complex.exp_zero,sub_zero,zero_sub,neg_div,neg_neg] at h
  apply mul_left_cancel₀ hne
  rw [h]
  field_simp

def ramp (t x : ℝ) : ℂ := (t:ℂ)^2 * (↑(max x 0)*Complex.exp ((-t:ℂ)*x))

theorem ramp_zero (t : ℝ) {x : ℝ} (hx : x ∉ Set.Ioi (0:ℝ)) : ramp t x = 0 := by
  simp only [Set.mem_Ioi,not_lt] at hx
  simp [ramp,max_eq_right hx]

theorem ramp_integrable (ht : 0 < t) : Integrable (ramp t) := by
  have h := expLinear_integrable (z := -(t:ℂ)) (by simpa)
  apply IntegrableOn.integrable_of_forall_notMem_eq_zero (s := Set.Ioi 0) _
    (fun x hx => ramp_zero t hx)
  apply IntegrableOn.congr_fun (h.const_mul ((t:ℂ)^2)) _ measurableSet_Ioi
  intro x hx
  simp only [ramp,max_eq_left (Set.mem_Ioi.mp hx).le]

theorem ramp_fourier (ht : 0 < t) (w : ℝ) :
    𝓕 (ramp t) w = weight t (2*π*w) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  let z := -ray t (2*π*w)
  have hz : z.re < 0 := by rw [show z = _ from rfl,Complex.neg_re,ray_re]; linarith
  have h (x : ℝ) (hx : x ∈ Set.Ioi (0:ℝ)) :
      Complex.exp (↑(-2 * π * x * w) * I) • ramp t x =
        (t:ℂ)^2 * ((x:ℂ)*Complex.exp (z*x)) := by
    rw [ramp,max_eq_left (Set.mem_Ioi.mp hx).le,smul_eq_mul]
    rw [show z*x = ↑(-2*π*x*w)*I + (-t:ℂ)*x by unfold z ray; push_cast; ring,
      Complex.exp_add]
    ring
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := Set.Ioi 0) (fun x hx => by rw [ramp_zero t hx,smul_zero]),
    setIntegral_congr_fun measurableSet_Ioi h,integral_const_mul,expLinear_integral hz]
  unfold weight z
  rw [neg_sq,div_pow,mul_one_div]


theorem weight_int (ht : 0 < t) : Integrable (weight t) :=
  (integrable_norm_iff (weight_cont ht).aestronglyMeasurable).mp (weight_integrable ht)

theorem ramp_inverse (ht : 0 < t) (x : ℝ) :
    (∫ v, weight t v * rot (v*x)) = ((2*π:ℝ):ℂ) * ramp t x := by
  have hπ : 0 < 2*π := by positivity
  have hc : Continuous (ramp t) := by unfold ramp; fun_prop
  have hi : Integrable (𝓕 (ramp t)) := by
    rw [funext (ramp_fourier ht)]
    exact (weight_int ht).comp_mul_left' hπ.ne'
  have h := (ramp_integrable ht).fourierInv_fourier_eq hi (hc.continuousAt (x := x))
  rw [Real.fourierInv_eq_fourier_neg,Real.fourier_real_eq_integral_exp_smul] at h
  let f := fun w : ℝ => Complex.exp (↑(-2*π*w*(-x))*I) • 𝓕 (ramp t) w
  change (∫ w, f w) = ramp t x at h
  have he (v : ℝ) : f (v/(2*π)) = weight t v * rot (v*x) := by
    unfold f
    rw [ramp_fourier ht,mul_div_cancel₀ _ hπ.ne',
      show -2*π*(v/(2*π))*(-x) = v*x by field_simp,smul_eq_mul,rot,mul_comm]
  simp_rw [← he]
  rw [Measure.integral_comp_div f,h,abs_of_pos hπ,Complex.real_smul]

theorem weight_rot_int (ht : 0 < t) (x : ℝ) :
    Integrable (fun v => weight t v * rot (v*x)) := by
  have hc : Continuous (fun v => weight t v * rot (v*x)) := by
    have hw := weight_cont ht
    unfold rot
    fun_prop
  apply (weight_integrable ht).mono' hc.aestronglyMeasurable
  exact Eventually.of_forall fun v => by simp [rot_norm]

end SmallCaps.Tilt


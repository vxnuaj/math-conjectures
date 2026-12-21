import EvenKhintchine.Fourier
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

noncomputable section
namespace EK
open MeasureTheory Set
variable {p : ℝ}

def integrand (p x : ℝ) := x^(-1-p) * remCos 1 x
def constant (p : ℝ) := ∫ x in Ioi 0, integrand p x
def density (p x : ℝ) := ENNReal.ofReal (x^(-1-p) / constant p)
def nu (p : ℝ) := (volume.restrict (Ioi (0:ℝ))).withDensity (density p)

theorem rem_pos {x : ℝ} (hx : 0 < x) : 0 < remCos 1 x := by
  have ht := Real.abs_sin_lt_abs (show x/2 ≠ 0 by linarith)
  have hs := pow_lt_pow_left₀ ht (abs_nonneg _) (show (2:ℕ) ≠ 0 by decide)
  rw [sq_abs, sq_abs] at hs
  have hc := Real.cos_two_mul' (x/2)
  rw [show 2*(x/2) = x by ring] at hc
  unfold remCos
  rw [one_mul]
  linarith [Real.sin_sq_add_cos_sq (x/2)]

theorem integrand_int (hp : 2 < p) (hq : p < 3) :
    IntegrableOn (integrand p) (Ioi 0) := by
  have hm : Measurable (integrand p) := by unfold integrand remCos; fun_prop
  rw [← Ioc_union_Ioi_eq_Ioi (show (0:ℝ) ≤ 1 by norm_num)]
  apply IntegrableOn.union
  · have hi : IntegrableOn (fun _ : ℝ => (1:ℝ)) (Ioc 0 1) := by
      exact integrableOn_const (measure_Ioc_lt_top.ne)
    apply Integrable.mono' hi hm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    obtain ⟨hx,hx1⟩ := hx
    have hh : remCos 1 x ≤ x^4 := by
      have hc := Real.cos_bound (show |x| ≤ 1 by rwa [abs_of_pos hx])
      rw [abs_of_pos hx] at hc
      unfold remCos
      rw [one_mul]
      linarith [(abs_le.mp hc).2, pow_nonneg hx.le 4]
    rw [integrand, Real.norm_eq_abs, abs_of_pos (mul_pos (Real.rpow_pos_of_pos hx _) (rem_pos hx))]
    calc
      _ ≤ x ^ (-1-p) * x^4 := mul_le_mul_of_nonneg_left hh (Real.rpow_nonneg hx.le _)
      _ = x ^ (3-p) := by
        rw [← Real.rpow_natCast x 4, ← Real.rpow_add hx]
        push_cast
        ring_nf
      _ ≤ 1 := Real.rpow_le_one hx.le hx1 (by linarith)
  · have ht := integrableOn_Ioi_rpow_of_lt (show 1-p < -1 by linarith) (show (0:ℝ)<1 by norm_num)
    apply Integrable.mono' ht hm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx' : 0 < x := lt_trans zero_lt_one hx
    have hh : remCos 1 x ≤ x^2 := by
      unfold remCos
      rw [one_mul]
      linarith [Real.cos_le_one x,sq_nonneg x]
    rw [integrand, Real.norm_eq_abs, abs_of_pos (mul_pos (Real.rpow_pos_of_pos hx' _) (rem_pos hx'))]
    calc
      _ ≤ x ^ (-1-p) * x^2 := mul_le_mul_of_nonneg_left hh (Real.rpow_nonneg hx'.le _)
      _ = x ^ (1-p) := by rw [← Real.rpow_two, ← Real.rpow_add hx']; ring_nf

theorem constant_pos (hp : 2 < p) (hq : p < 3) : 0 < constant p := by
  have hh : ∀ x ∈ Ioi (0:ℝ), 0 < integrand p x :=
    fun _ hx => mul_pos (Real.rpow_pos_of_pos hx _) (rem_pos hx)
  have ha : 0 ≤ᵐ[volume.restrict (Ioi (0:ℝ))] integrand p := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx using (hh x hx).le
  apply (setIntegral_pos_iff_support_of_nonneg_ae ha (integrand_int hp hq)).mpr
  rw [inter_eq_self_of_subset_right (show Ioi (0:ℝ) ⊆ Function.support (integrand p)
    from fun x hx => (hh x hx).ne'), Real.volume_Ioi]
  exact ENNReal.zero_lt_top

private theorem scaled (hp : 2 < p) (hq : p < 3) (b : ℝ) :
    Integrable (remCos b) (nu p) ∧ (∫ x, remCos b x ∂nu p) = |b| ^ p := by
  by_cases hb : b = 0
  · subst b
    rw [show remCos 0 = fun _ => 0 by ext; simp [remCos]]
    simp [Real.zero_rpow (show p ≠ 0 by linarith)]
  have hb' := abs_pos.mpr hb
  have hi := constant_pos hp hq
  have hm : Measurable (density p) := by unfold density; fun_prop
  have hf : ∀ᵐ x ∂volume.restrict (Ioi (0:ℝ)), density p x < ⊤ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  unfold nu
  rw [integrable_withDensity_iff_integrable_smul₀' hm.aemeasurable hf,
    integral_withDensity_eq_integral_toReal_smul hm hf]
  have he : (fun x => (density p x).toReal • remCos b x) =ᵐ[volume.restrict (Ioi (0:ℝ))]
      fun x => (|b| ^ p * |b| / constant p) * integrand p (|b| *x) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    change 0 < x at hx
    have ha : remCos 1 (|b| *x) = remCos b x := by
      unfold remCos
      rw [one_mul]
      rcases le_total 0 b with h|h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h, neg_mul, Real.cos_neg, neg_sq]
    unfold density integrand
    rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul, ha, Real.mul_rpow hb'.le hx.le,
      Real.rpow_sub hb', Real.rpow_neg_one]
    have hpw := Real.rpow_pos_of_pos hb' p
    field_simp
  constructor
  · apply Integrable.congr _ he.symm
    apply Integrable.const_mul
    apply (integrableOn_Ioi_comp_mul_left_iff (integrand p) 0 hb').mpr
    simpa using integrand_int hp hq
  · rw [integral_congr_ae he, integral_const_mul, integral_comp_mul_left_Ioi _ 0 hb',
      mul_zero, smul_eq_mul]
    change _ * (|b|⁻¹ * constant p) = _
    field_simp

theorem scale_law (hp : 2 < p) (hq : p < 3) : ScaleLaw p (nu p) :=
  ⟨fun b => (scaled hp hq b).1, fun b => (scaled hp hq b).2⟩
end EK

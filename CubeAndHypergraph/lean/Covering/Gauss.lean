import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! The normal distribution function, its derivative, and a one-sided tail bound. -/
open Real Filter Set MeasureTheory Topology
noncomputable section
namespace Covers.Gauss

def Z : ℝ := √(π / (1 / 2))
def kernel (x : ℝ) := exp (-(1/2) * x^2)
def φ (x : ℝ) := kernel x / Z
def Φ (x : ℝ) := 1 / 2 + (∫ t in (0:ℝ)..x, kernel t) / Z

lemma Z_pos : 0 < Z := by unfold Z; positivity
lemma pos (x : ℝ) : 0 < φ x := div_pos (exp_pos _) Z_pos
lemma bound (x : ℝ) : φ x ≤ 1 / Z :=
  div_le_div_of_nonneg_right (exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])) Z_pos.le

lemma deriv_φ (x : ℝ) : HasDerivAt φ (-x * φ x) x := by
  have h := ((((hasDerivAt_id' x).pow 2).const_mul (-(1/2):ℝ)).exp).div_const Z
  unfold φ kernel
  convert h using 1 <;> first | rfl | (simp; ring)

lemma deriv_Φ (x : ℝ) : HasDerivAt Φ (φ x) x := by
  have hc : Continuous kernel := by unfold kernel; fun_prop
  have h := intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable (0:ℝ) x) hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  exact (h.div_const Z).const_add (1/2)

theorem continuous : Continuous Φ := continuous_iff_continuousAt.mpr fun x =>
  (deriv_Φ x).continuousAt

theorem strict : StrictMono Φ := by
  apply strictMono_of_deriv_pos
  intro x
  rw [(deriv_Φ x).deriv]
  exact pos x

theorem top : Tendsto Φ atTop (𝓝 1) := by
  have h := intervalIntegral_tendsto_integral_Ioi (0:ℝ)
    (integrable_exp_neg_mul_sq (show (0:ℝ) < 1/2 by norm_num)).integrableOn
    (show Tendsto (fun x : ℝ => x) atTop atTop from tendsto_id)
  rw [integral_gaussian_Ioi] at h
  have hg : Tendsto (fun x => ∫ t in (0:ℝ)..x, kernel t) atTop (𝓝 (Z/2)) := h
  have hh : 1/2 + Z/2 / Z = 1 := by
    have hp := Z_pos; field_simp; ring
  rw [← hh]
  exact tendsto_const_nhds.add (hg.div_const Z)

lemma even (x : ℝ) : φ (-x) = φ x := by simp [φ,kernel]
lemma half : Φ 0 = 1/2 := by simp [Φ]

theorem reflect (x : ℝ) : Φ (-x) = 1 - Φ x := by
  have e := intervalIntegral.integral_comp_neg (f := kernel) (a := x) (b := 0)
  simp only [neg_zero, show (fun t => kernel (-t)) = kernel from
    funext fun _ => by simp [kernel]] at e
  unfold Φ
  rw [← e, intervalIntegral.integral_symm]
  ring

theorem bot : Tendsto Φ atBot (𝓝 0) := by
  have h := top.comp tendsto_neg_atBot_atTop
  have he : Φ = fun x => 1 - Φ (-x) := by funext x; rw [reflect]; ring
  rw [he]
  simpa using (tendsto_const_nhds (x := (1:ℝ))).sub h

theorem mem (x : ℝ) : Φ x ∈ Ioo (0:ℝ) 1 := by
  have h (y : ℝ) : Φ y < 1 := by
    apply lt_of_lt_of_le (strict (show y < y+1 by linarith))
    exact ge_of_tendsto top ((eventually_ge_atTop _).mono fun _ hx => strict.monotone hx)
  exact ⟨by linarith [h (-x),reflect x], h x⟩

lemma lipschitz (x y : ℝ) : |Φ x - Φ y| ≤ (1 / Z) * |x-y| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := Φ) (f' := φ) (C := 1 / Z) (fun z _ => (deriv_Φ z).hasDerivWithinAt)
    (fun z _ => by rw [Real.norm_eq_abs, abs_of_pos (pos z)]; exact bound z)
    (convex_univ : Convex ℝ (univ : Set ℝ)) (mem_univ y) (mem_univ x)
  simpa using h

/-- The upper Mills inequality follows by comparing the tangent tails. -/
theorem mills (x : ℝ) : x * (1 - Φ x) ≤ φ x := by
  let f := fun t => φ t + x * Φ t
  have hd (t) : HasDerivAt f ((x-t)*φ t) t := by
    convert (deriv_φ t).add ((deriv_Φ t).const_mul x) using 1 <;> first | rfl | ring
  have hm : AntitoneOn f (Ici x) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici x)
      (fun z _ => (hd z).continuousAt.continuousWithinAt)
      (fun z _ => (hd z).differentiableAt.differentiableWithinAt) ?_
    intro z hz
    rw [(hd z).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (interior_subset hz)) (pos z).le
  have h : x * 1 ≤ f x := by
    apply le_of_tendsto (top.const_mul x)
    filter_upwards [eventually_ge_atTop x] with t ht
    exact (le_add_of_nonneg_left (pos t).le).trans (hm (le_refl x) ht ht)
  dsimp [f] at h
  linarith

lemma lower_mills (x : ℝ) : -x * Φ x ≤ φ x := by
  simpa [reflect,even] using mills (-x)

end Covers.Gauss

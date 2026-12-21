import SmallCaps.PeakIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

noncomputable section
namespace SmallCaps.Tilt
open Real Finset MeasureTheory
variable {n : ℕ} {a : Vec n} {t v x : ℝ}

/-! Hyperbolic inequalities for an arbitrary real (signed) tilt.
The shift deficit controls the lost variance. -/

theorem from_zero {f g : ℝ → ℝ} (hf : ∀ y, HasDerivAt f (g y) y)
    (h₀ : f 0 = 0) (hg : ∀ y, 0 ≤ y → 0 ≤ g y) (hx : 0 ≤ x) : 0 ≤ f x := by
  have hm : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · exact (continuous_iff_continuousAt.mpr fun y => (hf y).continuousAt).continuousOn
    · exact fun y _ => (hf y).differentiableAt.differentiableWithinAt
    intro y hy
    rw [(hf y).deriv]
    exact hg y (interior_subset hy)
  exact h₀.ge.trans (hm Set.self_mem_Ici hx hx)

def variance (x : ℝ) := 1 - tanh x ^ 2
def loss (x : ℝ) := x^2/2 - log (cosh x)

theorem variance_pos (x : ℝ) : 0 < variance x := sub_pos.mpr (tanh_sq_lt_one x)

theorem variance_le_one (x : ℝ) : variance x ≤ 1 :=
  sub_le_self _ (sq_nonneg _)

theorem variance_eq (x : ℝ) : variance x = 1 / cosh x^2 := by
  rw [variance,tanh_eq_sinh_div_cosh,div_pow]
  have h := cosh_pos x
  field_simp
  exact cosh_sq_sub_sinh_sq x

theorem tanh_deriv (x : ℝ) : HasDerivAt tanh (variance x) x := by
  rw [funext tanh_eq_sinh_div_cosh,variance_eq]
  convert (hasDerivAt_sinh x).fun_div (hasDerivAt_cosh x) (cosh_pos x).ne' using 1 <;> try rfl
  rw [← sq,← sq,cosh_sq_sub_sinh_sq]

theorem loss_deriv (x : ℝ) : HasDerivAt loss (x - tanh x) x := by
  convert (((hasDerivAt_id' x).fun_pow 2).div_const 2).fun_sub
    ((hasDerivAt_cosh x).log (cosh_pos _).ne') using 1 <;> try rfl
  rw [tanh_eq_sinh_div_cosh]
  norm_num

theorem variance_tanh (hx : 0 ≤ x) : x * variance x ≤ tanh x := by
  rw [variance_eq,tanh_eq_sinh_div_cosh]
  have h := cosh_pos x
  field_simp
  exact (self_le_sinh_iff.mpr hx).trans
    (le_mul_of_one_le_left (sinh_nonneg_iff.mpr hx) (one_le_cosh _))

theorem var_shift (hx : 0 ≤ x) : x*tanh x^2 ≤ 3*(x-tanh x) := by
  let F (z : ℝ) := 3*(z-tanh z)-z*tanh z^2
  let g (z : ℝ) := 2*tanh z*(tanh z-z*variance z)
  have h (z : ℝ) : HasDerivAt F (g z) z := by
    have hh := tanh_deriv z
    have h₁ := hasDerivAt_id' z
    convert ((h₁.fun_sub hh).const_mul 3).fun_sub (h₁.fun_mul (hh.fun_pow 2)) using 1 <;> try rfl
    unfold g variance
    norm_num
    ring
  apply sub_nonneg.mp (from_zero (f := F) h (by simp [F]) _ hx)
  intro z hz
  have ht : 0 ≤ tanh z := by
    rw [tanh_eq_sinh_div_cosh]
    exact div_nonneg (sinh_nonneg_iff.mpr hz) (cosh_pos _).le
  exact mul_nonneg (by positivity) (sub_nonneg.mpr (variance_tanh hz))

theorem shift_loss (hx : 0 ≤ x) : x*(x-tanh x) ≤ 4*loss x := by
  let F (z : ℝ) := 4*loss z - z*(z-tanh z)
  let g (z : ℝ) := 3*(z-tanh z)-z*tanh z^2
  have h (z : ℝ) : HasDerivAt F (g z) z := by
    have h₁ := hasDerivAt_id' z
    convert ((loss_deriv z).const_mul 4).fun_sub
      (h₁.fun_mul (h₁.fun_sub (tanh_deriv z))) using 1 <;> try rfl
    unfold g variance
    ring
  exact sub_nonneg.mp (from_zero (f := F) h (by simp [F,loss])
    (fun _ hz => sub_nonneg.mpr (var_shift hz)) hx)

theorem scalar_bounds (x : ℝ) :
    x^2*tanh x^2 ≤ 3*(x*(x-tanh x)) ∧ x*(x-tanh x) ≤ 4*loss x := by
  suffices ∀ z : ℝ, 0 ≤ z →
      z^2*tanh z^2 ≤ 3*(z*(z-tanh z)) ∧ z*(z-tanh z) ≤ 4*loss z by
    rcases le_total 0 x with h|h
    · exact this x h
    simpa only [loss,tanh_neg,neg_sq,cosh_neg,show -x - -tanh x = -(x-tanh x) by ring,neg_mul_neg] using this (-x) (neg_nonneg.mpr h)
  intro z hz
  exact ⟨by linarith only [mul_le_mul_of_nonneg_left (var_shift hz) hz],shift_loss hz⟩

theorem variance_bound (x : ℝ) : x^2 * variance x ≤ tanh x^2 := by
  have h : x^2 ≤ sinh x^2 := by
    rcases le_total 0 x with hx|hx
    · exact pow_le_pow_left₀ hx (self_le_sinh_iff.mpr hx) _
    simpa only [sinh_neg,neg_sq] using pow_le_pow_left₀ (neg_nonneg.mpr hx)
      (self_le_sinh_iff.mpr (neg_nonneg.mpr hx)) 2
  rw [variance_eq,tanh_eq_sinh_div_cosh,div_pow,← mul_div_assoc,mul_one]
  exact div_le_div_of_nonneg_right h (sq_nonneg _)

end SmallCaps.Tilt


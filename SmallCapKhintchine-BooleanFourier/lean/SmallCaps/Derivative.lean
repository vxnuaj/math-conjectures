import SmallCaps.Slope
import Mathlib.Tactic.LinearCombination

noncomputable section
namespace SmallCaps
open Finset Real MeasureTheory
variable {m : ℕ}

theorem response_deriv (t : ℝ) : HasDerivAt response (2 * φ t) t :=
  (intervalIntegral.integral_hasDerivAt_right (φ_continuous.intervalIntegrable 0 t)
    (φ_continuous.stronglyMeasurableAtFilter _ _) φ_continuous.continuousAt).const_mul 2

theorem φ_deriv (t : ℝ) : HasDerivAt φ (-t * φ t) t := by
  have h := (((((hasDerivAt_id' t).fun_pow 2).neg).div_const 2).exp).div_const (√(2*π))
  unfold φ
  convert h using 1 <;> try rfl
  simp only [Pi.neg_apply]
  push_cast
  ring

def speed (m : ℕ) (t : ℝ) := E fun x : Cube m => 2 * (walk x)^2 * φ (t * walk x)

theorem corr_deriv (m : ℕ) (t : ℝ) : HasDerivAt (corr m) (speed m t) t := by
  unfold corr speed E
  apply HasDerivAt.div_const
  apply HasDerivAt.fun_sum
  intro x _
  have h := ((response_deriv (t * |walk x|)).comp t
    ((hasDerivAt_id' t).mul_const |walk x|)).const_mul |walk x|
  have hφ : φ (t * |walk x|) = φ (t * walk x) := by simp [φ, mul_pow]
  rw [hφ] at h
  convert h using 1 <;> try rfl
  linear_combination -2 * φ (t * walk x) * (sq_abs (walk x))

theorem R_deriv (m : ℕ) (t : ℝ) : HasDerivAt (R m) (-t * speed m t) t := by
  unfold R speed E
  have h : HasDerivAt (fun z => ∑ i : Cube m, φ (z * walk i))
      (∑ i : Cube m, -t * (walk i)^2 * φ (t * walk i)) t := by
    apply HasDerivAt.fun_sum
    intro x _
    have h := (φ_deriv (t * walk x)).comp t ((hasDerivAt_id' t).mul_const (walk x))
    convert h using 1 <;> try rfl
    ring
  convert (h.div_const ((2:ℝ)^m)).const_mul 2 using 1 <;> try rfl
  rw [← mul_div_assoc, ← mul_div_assoc]
  congr 1
  rw [mul_sum,mul_sum]
  exact sum_congr rfl fun i _ => by ring

/-- Integrated scalar comparison without differentiating an inverse. -/
theorem square_increment (ho : Odd m) {x t θ : ℝ}
    (hxt : corr m x ≤ corr m t)
    (hbound : ∀ z ∈ Set.Icc x t, 2*z*R m z ≤ θ) :
    R m x ^ 2 ≤ R m t ^ 2 + θ * (corr m t - corr m x) := by
  let F := fun y => R m y ^ 2 + θ * corr m y
  have hd : ∀ z, HasDerivAt F ((θ - 2*z*R m z) * speed m z) z := by
    intro z
    have h := ((R_deriv m z).fun_pow 2).fun_add ((corr_deriv m z).const_mul θ)
    convert h using 1 <;> try rfl
    push_cast
    ring
  have hF : MonotoneOn F (Set.Icc x t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact (continuous_iff_continuousAt.mpr fun z => (hd z).continuousAt).continuousOn
    · exact fun z _ => (hd z).differentiableAt.differentiableWithinAt
    intro z hz
    rw [(hd z).deriv]
    apply mul_nonneg (sub_nonneg.mpr (hbound z (interior_subset hz)))
    rw [← (corr_deriv m z).deriv]
    exact (corr_increasing ho).monotone.deriv_nonneg
  have hx := (corr_increasing ho).le_iff_le.mp hxt
  have h := hF (Set.left_mem_Icc.mpr hx) (Set.right_mem_Icc.mpr hx) hx
  unfold F at h
  linarith only [h]

end SmallCaps

import Completion.Rounding

/-! Homogeneity without any tree-degree assumptions beyond those already
proved. For the polynomial ratio we use the normalized projection. -/
noncomputable section
open Finset
open scoped Classical
namespace Ferrers.Bipartite

def rescale {A : Type} (t : ℝ) (x : A → ℝ) := fun a => x a / t

variable {A B : Type} [Fintype A] [Fintype B]
  {x : A → ℝ} {y : B → ℝ} {t : ℝ} (ht : 0 < t) (E : Finset (A × B))

omit [Fintype A] in
theorem rescale_pos (hx : ∀ a, 0 < x a) : 0 < t → ∀ a, 0 < rescale t x a :=
  fun h a => div_pos (hx a) h

theorem scaled_checks (x : A → ℝ) (y : B → ℝ) (t : ℝ) :
    checkMass (rescale t x) (rescale t y) E = checkMass x y E / t^4 := by
  rw [checkMass,checkMass,sum_div]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_div]
  refine sum_congr rfl fun d _ => ?_
  split
  · simp only [rescale,← sum_div]
    simp only [div_eq_mul_inv,← inv_pow]
    ring
  simp

include ht in
theorem scaled_density (x : A → ℝ) (y : B → ℝ) :
    checkDensity (rescale t x) (rescale t y) E = checkDensity x y E := by
  rw [checkDensity,checkDensity,scaled_checks]
  simp only [rescale,← sum_div]
  rw [div_pow,div_pow,div_mul_div_comm,← pow_add,div_div_div_cancel_right₀ (pow_ne_zero _ ht.ne')]

variable [DecidableEq A] [DecidableEq B]

theorem scaled_cost (x : A → ℝ) (y : B → ℝ) (D : Finset (A × B)) (t : ℝ) :
    rawCost (rescale t x) (rescale t y) E D = rawCost x y E D / t^2 := by
  simp only [rawCost,rescale,mul_sum,sum_div]
  refine sum_congr rfl fun b _ => sum_congr rfl fun a _ => ?_
  simp only [div_eq_mul_inv,← inv_pow]
  ring

include ht in
theorem scaled_distance (x : A → ℝ) (y : B → ℝ) :
    distance (rescale t x) (rescale t y) E = distance x y E := by
  refine inf'_congr _ rfl fun D _ => ?_
  rw [cost,cost,scaled_cost]
  simp only [rescale,← sum_div]
  rw [div_mul_div_comm,← sq t,div_div_div_cancel_right₀ (pow_ne_zero _ ht.ne')]

variable [Nonempty A] [Nonempty B] (hx : ∀ a, 0 < x a) (hy : ∀ b, 0 < y b)

omit [DecidableEq A] [DecidableEq B] in
theorem normalized_rescale :
    normal (weight (rescale t x) (rescale t y))
        (weight_pos (rescale_pos hx ht) (rescale_pos hy ht)) =
      normal (weight x y) (weight_pos hx hy) := by
  unfold normal
  congr 1
  funext i u
  cases i <;> simp only [weight,rescale,← sum_div,div_div_div_cancel_right₀ ht.ne']

include hx hy ht in
theorem scaled_ratio :
    weightedRatio (rescale t x) (rescale t y) E = weightedRatio x y E := by
  let o := points A B (Classical.arbitrary A,Classical.arbitrary B)
  rw [← graph_normalization (rescale_pos hx ht) (rescale_pos hy ht) o,
    ← graph_normalization hx hy o,ratio,ratio,bridge _ (weight_pos (rescale_pos hx ht)
      (rescale_pos hy ht)) o,bridge _ (weight_pos hx hy) o,normalized_rescale ht hx hy]

end Ferrers.Bipartite

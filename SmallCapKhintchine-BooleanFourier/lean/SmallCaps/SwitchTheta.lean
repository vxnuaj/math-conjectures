import SmallCaps.Numerical
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation

noncomputable section
namespace SmallCaps.Switch
open Real Finset Filter Topology MeasureTheory
variable {m n k j l : ℕ} {x y z t a b r h θ : ℝ}

/-! Strict underestimation on the full odd grid. -/

def gauss (a : ℝ) (n : ℕ) := exp (-π*a*(n:ℝ)^2)
def tail (a : ℝ) := ∑' n : ℕ, gauss a (n+1)
def oddSum (a : ℝ) := ∑' n : ℕ, gauss a (2*n+1)

theorem series (ha : 0 < a) : Summable (gauss a) := by
  have ht : Summable (fun n : ℕ => exp (-(π*a)*n)) := by
    simpa using summable_pow_mul_exp_neg_nat_mul 0 (show 0 < π*a by positivity)
  apply Summable.of_nonneg_of_le (fun _ => (exp_pos _).le) _ ht
  intro n
  apply exp_le_exp.mpr
  have hu : (n:ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) n
  rw [neg_mul]
  exact mul_le_mul_of_nonpos_left hu (neg_nonpos.mpr (by positivity))

theorem tail_series (ha : 0 < a) : Summable (fun n => gauss a (n+1)) :=
  (summable_nat_add_iff 1).mpr (series ha)

theorem odd_series (ha : 0 < a) : Summable (fun n => gauss a (2*n+1)) :=
  (series ha).comp_injective (i := fun n => 2*n+1) (by intro i j h; change 2*i+1=2*j+1 at h; omega)

theorem symmetric (ha : 0 < a) :
    ∑' n : ℤ, exp (-π*a*(n:ℝ)^2) = 1+2*tail a := by
  let f : ℤ → ℝ := fun n => exp (-π*a*(n:ℝ)^2)
  have h1 : (fun n : ℕ => f n) = gauss a := by ext; simp [f,gauss]
  have h2 : (fun n : ℕ => f (-(n+1))) = (fun n : ℕ => gauss a (n+1)) := by
    ext; simp [f,gauss]; left; ring
  have he := tsum_of_nat_of_neg_add_one (f := f) (by rw [h1]; exact series ha)
    (by rw [h2]; exact tail_series ha)
  rw [h1,h2,(series ha).tsum_eq_zero_add] at he
  change ∑' n, f n = _
  rw [he,show gauss a 0 = 1 by simp [gauss]]
  unfold tail
  ring

theorem theta (ha : 0 < a) :
    1+2*tail a = (1/√a)*(1+2*tail (1/a)) := by
  have he := Real.tsum_exp_neg_mul_int_sq ha
  rw [symmetric ha,← Real.sqrt_eq_rpow,show -π/a = -π*(1/a) by ring,
    symmetric (by positivity : 0 < 1/a)] at he
  exact he

theorem split_tail (ha : 0 < a) : oddSum a + tail (4*a) = tail a := by
  have he : (fun n : ℕ => gauss a (2*n+1+1)) = (fun n : ℕ => gauss (4*a) (n+1)) := by
    ext n
    unfold gauss
    push_cast
    congr 1
    ring
  have hx := tsum_even_add_odd (f := fun n => gauss a (n+1)) (odd_series ha)
    (by rw [he]; exact tail_series (by positivity))
  rw [he] at hx
  exact hx

theorem odd_more (ha : 0 < a) : tail (4*a) < oddSum a := by
  have hl : ∀ n : ℕ, gauss (4*a) (n+1) < gauss a (2*n+1) := by
    intro n
    apply exp_lt_exp.mpr
    push_cast
    linarith only [show 0 < π*a*(4*(n:ℝ)+3) by positivity]
  exact Summable.tsum_lt_tsum (fun i => (hl i).le) (hl 0)
    (tail_series (by positivity)) (odd_series ha)

theorem odd_under (ha : 0 < a) : 4*√a*oddSum a < 1 := by
  have ht : √(4*a) = 2*√a := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [sq_sqrt (by positivity),mul_pow,sq_sqrt ha.le]; ring
  have hh := theta ha
  have h4 := theta (show 0 < 4*a by positivity)
  rw [ht] at h4
  field_simp at hh h4
  rw [mul_comm a 4] at h4
  have hm := odd_more (show 0 < 1/(4*a) by positivity)
  have hs := split_tail (show 0 < 1/(4*a) by positivity)
  rw [show 4*(1/(4*a))=1/a by field_simp] at hm hs
  linarith only [hh,h4,hm,hs,congrArg (fun y => √a*y) (split_tail ha)]

end SmallCaps.Switch


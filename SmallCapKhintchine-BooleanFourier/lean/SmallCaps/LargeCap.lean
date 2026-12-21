import SmallCaps.Sharp
import SmallCaps.Response
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FinCases

/-! A five-bit obstruction to the all-cap Boolean formula. -/
noncomputable section
namespace SmallCaps
open Real Finset Filter Topology

theorem density_eighth {t : ℝ} (ht : 0 < t) (he : response t = 7/8) : 2*φ t < 1/4 := by
  rcases le_total t (154/100) with h|h
  · have hr : 1/2 < millsTest t := by
      unfold millsTest
      rw [lt_div_iff₀ (by positivity)]
      nlinarith [mul_nonneg ht.le (sub_nonneg.mpr h)]
    linarith only [he, mills_lower t ht.le, mul_lt_mul_of_pos_left hr (φ_pos t)]
  have hp : (5:ℝ)/2 ≤ √(2*π) := le_sqrt_of_sq_le (by linarith [pi_gt_d2])
  have hx : (16:ℝ)/5 < exp (t^2/2) := by
    have h₁ : 118/100 ≤ t^2/2-1+1 := by nlinarith
    have h₂ := mul_lt_mul_of_pos_right exp_one_gt_d9 (exp_pos (t^2/2-1))
    rw [← exp_add,show 1+(t^2/2-1)=t^2/2 by ring] at h₂
    linarith only [h₁,h₂, Real.add_one_le_exp (t^2/2-1)]
  rw [φ,neg_div,exp_neg,← mul_div_assoc,div_lt_iff₀ (by positivity),← div_eq_mul_inv,
      div_lt_iff₀ (by positivity)]
  linarith only [mul_lt_mul_of_pos_left hx (show (0:ℝ)<5/2 by norm_num),
    mul_le_mul_of_nonneg_right hp (exp_pos (t^2/2)).le]

def overrideBit (x : Cube 5) : Bool :=
  if x 1 = x 2 ∧ x 2 = x 3 ∧ x 3 = x 4 then x 1 else x 0

def overrideSign (x : Cube 5) : ℝ := if overrideBit x then 1 else -1

set_option maxHeartbeats 600000 in
theorem override_count (i : Fin 5) :
    (∑ x : Cube 5, (if overrideBit x then (1:ℤ) else -1) *
      (if x i then (1:ℤ) else -1)) = if i = 0 then 28 else 4 := by
  fin_cases i <;> decide +kernel

theorem override_coeff (i : Fin 5) :
    coeff overrideSign i = if i = 0 then 7/8 else 1/8 := by
  have h := congrArg (fun z : ℤ => (z : ℝ)) (override_count i)
  push_cast at h
  unfold coeff overrideSign X E
  rw [h]
  split <;> norm_num

theorem override_witness : 53/64 ∈ Fset (7/8) := by
  refine ⟨5,overrideSign,?_,?_,?_⟩
  · intro x; unfold overrideSign; split <;> norm_num
  · intro i; rw [override_coeff]; split <;> norm_num
  · simp only [W,normSq,override_coeff]
    norm_num [Fin.sum_univ_succ]

theorem all_cap_obstruction :
    Finterval 1 (7/8) ∧ (∃! t, slope 1 (7/8) t) ∧ 53/64 ∈ Fset (7/8) ∧
    ∀ t, slope 1 (7/8) t → max (V 3) (J 1 (7/8) t) < 53/64 := by
  have hu : 7/8 < u 1 := by norm_num [u]
  refine ⟨⟨?_,hu⟩,solve_slope (by decide) (by norm_num) hu,override_witness,?_⟩
  · norm_num [u,Nat.choose]
  intro t ht
  have hw (x : Cube 1) : |walk x| = 1 := by
    simp only [walk,Fin.sum_univ_one,X]
    split <;> norm_num
  have he := ht.2
  simp only [corr,hw,one_mul,mul_one,E_const,Nat.cast_one] at he
  have hr : R 1 t = 2*φ t := by
    have hp (x : Cube 1) : φ (t*walk x) = φ t := by
      have h : walk x ^ 2 = 1 := by rw [← sq_abs,hw,one_pow]
      simp [φ,mul_pow,h]
    simp only [R,hp,E_const]
  have hs := density_eighth ht.1 he
  rw [max_lt_iff,V_formula,J,hr]
  constructor
  · norm_num [u,Nat.choose]
  · norm_num
    nlinarith [φ_pos t]

end SmallCaps

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

noncomputable section
namespace EK.Cert
open Filter Real Finset
def ct (z : ℝ) (i : ℕ) := (-1:ℝ)^i*z^i/(↑(2*i).factorial)
def cosP (z : ℝ) (m : ℕ) := ∑ i ∈ range (m+1), ct z i

private theorem paired {z : ℝ} (hz : 0 ≤ z) (h : z ≤ 36) {m i : ℕ}
    (hi : 4 ≤ i) (he : i = m + 2*(i/2-m/2)) :
    (-1:ℝ)^m * (ct z i + ct z (i+1)) ≥ 0 := by
  have ha : (-1:ℝ)^i = (-1:ℝ)^m := by
    conv_lhs => rw [he,pow_add,pow_mul]
    norm_num
  unfold ct
  rw [pow_succ (-1:ℝ) i,ha,mul_add,← mul_div_assoc,← mul_div_assoc]
  have hb : (-1:ℝ)^m * (-1)^m = 1 := by rw [← mul_pow]; simp
  rw [← mul_assoc,hb,← mul_assoc,← mul_assoc,hb,one_mul,one_mul,neg_one_mul,neg_div,
    ← sub_eq_add_neg,ge_iff_le,sub_nonneg]
  rw [div_le_div_iff₀ (by positivity) (by positivity),show 2*(i+1) = (2*i+1)+1 by omega,
    Nat.factorial_succ,Nat.factorial_succ,pow_succ]
  push_cast
  have hi' : (4:ℝ) ≤ i := by exact_mod_cast hi
  have hc : z ≤ (2*(i:ℝ)+1+1)*(2*i+1) := by nlinarith
  linarith only [mul_le_mul_of_nonneg_right hc
    (show 0 ≤ z^i * (↑(2*i).factorial:ℝ) by positivity)]

theorem taylor {x : ℝ} (hx : x^2 ≤ 36) {m : ℕ} (hm : 3 ≤ m) :
    0 ≤ (-1:ℝ)^m*(cosP (x^2) m - cos x) := by
  let N := fun j : ℕ => m+1+2*j
  have hi (j) : 0 ≤ (-1:ℝ)^m*(cosP (x^2) m - ∑ i ∈ range (N j), ct (x^2) i) := by
    induction j with
    | zero => simp [N,cosP]
    | succ j ih =>
      rw [show N (j+1) = N j + 1 + 1 by unfold N; omega,sum_range_succ,sum_range_succ]
      have h : 0 ≤ (-1:ℝ)^(m+1)*(ct (x^2) (N j) + ct (x^2) (N j + 1)) :=
        paired (sq_nonneg x) hx (by unfold N;omega) (by unfold N;omega)
      rw [pow_succ] at h
      linarith
  have ht : Tendsto N atTop atTop := tendsto_atTop_mono (f:=fun i => i)
    (fun i => by unfold N; omega) tendsto_id
  have hh : HasSum (ct (x^2)) (cos x) := by
    unfold ct
    simpa [pow_mul] using hasSum_cos x
  exact ge_of_tendsto' (((hh.tendsto_sum_nat.comp ht).const_sub (cosP (x^2) m)).const_mul
    ((-1:ℝ)^m)) hi

theorem cos8 {x : ℝ} (hx : x^2 ≤ 36) :
    cos x ≤ 1-x^2*(1/2-x^2*(1/24-x^2/720+x^4/40320)) := by
  have h := taylor hx (by decide : 3 ≤ 4)
  norm_num [cosP,ct,sum_range_succ,Nat.factorial] at h
  linarith

def logs (z : ℝ) (m : ℕ) := ∑ i ∈ range m, z^i/((i:ℝ)+2)

theorem logbound {z : ℝ} (hz : 0 ≤ z) (ht : z < 1) (m : ℕ) :
    z+z^2*logs z m ≤ -log (1-z) := by
  have hh := hasSum_pow_div_log_of_abs_lt_one (by rwa [abs_of_nonneg hz] : |z| < 1)
  rw [← hh.tsum_eq]
  apply le_trans _ (hh.summable.sum_le_tsum (range (m+1)) fun _ _ => by positivity)
  rw [sum_range_succ',logs,mul_sum]
  simp only [zero_add,Nat.cast_zero,div_one,pow_one,Nat.cast_add,Nat.cast_one]
  rw [add_comm]
  apply add_le_add_left
  apply sum_le_sum
  intro i _
  rw [show i+1+1 = 2+i by omega,pow_add,show (i:ℝ)+1+1=i+2 by ring]
  exact le_of_eq (by ring)

end EK.Cert

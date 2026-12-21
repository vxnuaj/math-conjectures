import Covering.CubeLimit

/-! A single quantitative implication for varying alphabets. -/
open Real Filter Topology
noncomputable section
namespace Cube
variable {r q : ℕ}

lemma start_bound (hr : 64 ≤ r) (hq : 2 ≤ q) :
    start r q ≤ scale r q^(2*scale r q^13+6) := by
  have hB := scale_min hr hq
  let B := scale r q
  have hb : 128 ≤ B := hB
  have h : 12*r ≤ B^2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (scale_r hq r)
  have hj : 13 ≤ 2*B^13+4 := by
    have he : B ≤ B^13 := Nat.le_pow (by decide); omega
  have ha : cutDim r q ≤ B^(2*B^13+4) := by
    have hs := Nat.mul_le_mul h (Nat.pow_le_pow_left (scale_q hr q) (B^13))
    apply le_trans (Nat.pow_le_pow_left hs 2)
    rw [← pow_add,← pow_mul,show (2+B^13)*2 = 2*B^13+4 by omega]
  have h' : B^13 ≤ B^(2*B^13+4) := Nat.pow_le_pow_right (by omega) hj
  calc
    _ ≤ B*(B^(2*B^13+4)+B^(2*B^13+4)) := Nat.mul_le_mul_left _ (Nat.add_le_add h' ha)
    _ = B*2*B^(2*B^13+4) := by ring
    _ ≤ B*B*B^(2*B^13+4) := by gcongr; omega
    _ = _ := by rw [← sq,← pow_add,show 2+(2*B^13+4) = 2*B^13+6 by omega]

lemma start_log (hr : 64 ≤ r) (hq : 2 ≤ q) :
    log (start r q) ≤ 8*(r:ℝ)^13*(r+1)*((q:ℝ)^13 * (1+log q)) := by
  have hB := scale_pos hr hq
  have h0 : (0:ℝ) < start r q :=
    Nat.cast_pos.mpr (Nat.mul_pos hB (Nat.add_pos_left (Nat.pow_pos hB) _))
  have hr' : (0:ℝ) < r := Nat.cast_pos.mpr (by omega)
  have hq' : (0:ℝ) < q := Nat.cast_pos.mpr (by omega)
  apply le_trans (log_le_log h0 (Nat.cast_le.mpr (start_bound hr hq)))
  rw [Nat.cast_pow,log_pow]
  have h : 1 ≤ (scale r q:ℝ)^13 := one_le_pow₀ (by exact_mod_cast hB)
  have hx : log (scale r q) ≤ ((r:ℝ)+1)*(1+log q) := by
    rw [scale,Nat.cast_mul,log_mul hr'.ne' hq'.ne']
    nlinarith [log_le_sub_one_of_pos hr',log_natCast_nonneg q]
  push_cast
  apply le_trans (mul_le_mul
    (show 2*(scale r q:ℝ)^13+6 ≤ 8*(scale r q:ℝ)^13 by linarith) hx
      (log_natCast_nonneg _) (by positivity))
  rw [scale,Nat.cast_mul,mul_pow]
  exact le_of_eq (by ring)

end Cube

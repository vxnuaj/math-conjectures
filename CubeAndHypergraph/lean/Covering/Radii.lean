import Covering.Three
import Covering.BandMass

/-! Integer radii for the central interval, the shift, and the extra
bits used to make projected exceptions rare. -/
open Real
noncomputable section
namespace Cube.Focus

variable {r d a q l : ℕ}

def length (r d : ℕ) := d/r+1
def radius (r d : ℕ) := length (r^2) d

lemma length_pos (r d : ℕ) : 0 < length r d := Nat.succ_pos _

lemma length_low (hr : 0 < r) (d : ℕ) : d ≤ length r d*r :=
  (Nat.div_lt_iff_lt_mul hr |>.mp (Nat.lt_succ_self (d/r))).le

lemma length_high (hd : r ≤ d) : length r d*r ≤ 2*d := by
  rw [length,add_mul,one_mul]
  have := Nat.div_mul_le_self d r
  omega

lemma dim_low (_hr : 64 ≤ r) (hd : r^5 ≤ d) : r ≤ d :=
  le_trans (Nat.le_self_pow (by decide : 5 ≠ 0) _) hd

lemma dim_sq (hr : 64 ≤ r) (hd : r^5 ≤ d) : r^2 ≤ d :=
  (Nat.pow_le_pow_right (by omega : 0 < r) (by decide : 2 ≤ 5)).trans hd

lemma radius_var (hr : 64 ≤ r) (hd : r^5 ≤ d) : d*r ≤ radius r d ^ 2 := by
  have l := length_low (show 0 < r^2 by have : 0 < r := (by omega); positivity) d
  have hu := Nat.pow_le_pow_left l 2
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (r^2)^2 by have : 0 < r := (by omega); positivity)
  rw [show d*r*(r^2)^2 = d*r^5 by ring]
  exact (Nat.mul_le_mul_left _ hd).trans ((le_of_eq (sq d).symm).trans
    (hu.trans_eq (mul_pow _ _ 2)))

lemma backup_bits (hr : 64 ≤ r) (hd : r^5 ≤ d) :
    (1+r)*2*r^2*(d+1)^2 ≤ 2^length r d := by
  have rp : 0 < r := by omega
  have rd := dim_low hr hd
  have len := length_low rp d
  have big : 4 ≤ length r d := by
    have c : 4*r ≤ d := by nlinarith [dim_sq hr hd]
    exact Nat.le_of_mul_le_mul_right (c.trans len) rp
  have a : 4096*r^7 ≤ d^2 := by
    have b : 4096 ≤ r^3 := (by decide : 4096 ≤ 64^3).trans (Nat.pow_le_pow_left hr _)
    exact (Nat.mul_le_mul_right _ b).trans
      ((le_of_eq (show r^3*r^7 = (r^5)^2 by ring)).trans (Nat.pow_le_pow_left hd _))
  have c : (1+r)*2*r^2*(d+1)^2 ≤ 16*r^3*d^2 := by
    apply le_trans _ (le_of_eq (show (2*r)*2*r^2*(2*d)^2 = _ by ring))
    gcongr <;> omega
  apply Nat.le_of_mul_le_mul_right _ (show 0 < r^4 by positivity)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 4^4 by decide)
  calc
    _ ≤ 4^4 * (16*r^3*d^2*r^4) := by gcongr
    _ = 4096*r^7*d^2 := by ring
    _ ≤ d^2*d^2 := Nat.mul_le_mul_right _ a
    _ = d^4 := by ring
    _ ≤ (length r d*r)^4 := Nat.pow_le_pow_left len _
    _ ≤ _ := by
      rw [mul_pow,mul_left_comm (4^4)]
      have l := (bin_lower big).trans (Nat.mul_le_mul_left _ (Nat.choose_le_two_pow ..))
      nlinarith [Nat.mul_le_mul_right (r^4) l]

lemma shift_loss (hr : 64 ≤ r) (hd : r^5 ≤ d) (b c : ℕ)
    (hbc : c-b ≤ 2*radius r d) :
    ((c-b:ℕ):ℝ) / length r d ≤ 4*err r := by
  have a := length_high (dim_sq hr hd)
  have u := length_low (show 0 < r by omega) d
  have e : (c-b)*r ≤ 4*length r d := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < r by omega)
    have a' : radius r d * r^2 ≤ 2*d := a
    nlinarith [Nat.mul_le_mul_right (r^2) hbc]
  have rp : (0:ℝ) < r := Nat.cast_pos.mpr (by omega)
  have lp := length_pos r d
  rw [err,← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) rp]
  exact_mod_cast e

lemma shift_large (hr : 64 ≤ r) (d : ℕ) : (d:ℝ)/length r d ≤ r := by
  have lp := length_pos r d
  rw [div_le_iff₀ (by positivity),mul_comm]
  exact_mod_cast length_low (by omega : 0 < r) d

theorem central_mass [NeZero q] (hr : 64 ≤ r) (hd : r^5 ≤ d) (hq : 2 ≤ q) (hl : l ≤ d) :
    (1-err r)*(number q d l:ℝ) ≤
      middle q d l (left q (d-l) (radius r d)) (right q (d-l) (radius r d)) := by
  have ha : 0 < radius r d := length_pos ..
  apply le_trans _ (middle_bound hq hl ha)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply sub_le_sub_left
  have rp : 0 < r := by omega
  rw [err,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast radius_var hr hd
end Cube.Focus

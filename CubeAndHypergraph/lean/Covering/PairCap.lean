import Covering.BasicPrice
import Covering.Precision

/-! The pair cap is never smaller than 1/(m+1)^2 of a row. -/
noncomputable section
namespace Cube.Compress
variable {n d l q r t : ℕ}

lemma double_choose (a : ℕ) : a.choose 2 * 2 = a*(a-1) := by
  simpa using Nat.choose_succ_right_eq a 1

lemma cap_lower (q : ℕ) (hl : 2 ≤ l) (hd : l ≤ d) :
    number q d l ≤ (d-l+1)^2 * number q (d-2) (l-2) := by
  have h : d.choose 2 ≤ (d-l+1)^2*l.choose 2 := by
    have h1 : d ≤ (d-l+1)*l := by
      nlinarith [Nat.sub_add_cancel hd,Nat.mul_le_mul_left (d-l) hl]
    have h2 : d-1 ≤ (d-l+1)*(l-1) := by
      nlinarith [show d-1=d-l+(l-1) by omega,Nat.mul_le_mul_left (d-l) (show 1 ≤ l-1 by omega)]
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 2 by decide)
    rw [mul_assoc _ (l.choose 2),double_choose,double_choose]
    nlinarith only [Nat.mul_le_mul h1 h2]
  apply Nat.le_of_mul_le_mul_right _ (Nat.choose_pos hl)
  rw [pair_count q d hl,mul_right_comm _ (number ..)]
  exact Nat.mul_le_mul_right _ h

lemma cap_upper (hr : 64 ≤ r) (q : ℕ) (hl : 2 ≤ l) (hd : l < d)
    (hs : 8*r*(d-l) ≤ d) :
    r * number q d l ≤ (r+1)*number q (d-2) (l-2) := by
  have h : r*d.choose 2 ≤ (r+1)*l.choose 2 := by
    have hm : 1 ≤ d-l := by omega
    have diff : d-l+l = d := Nat.sub_add_cancel hd.le
    have h1 : d ≤ 2*l := by nlinarith [Nat.mul_le_mul_right (d-l) hr]
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 2 by decide)
    rw [mul_assoc,mul_assoc (r+1),double_choose,double_choose]
    have e : d*(d-1)-l*(l-1) ≤ 2*d*(d-l) := by
      rw [Nat.sub_le_iff_le_add]
      nlinarith [Nat.sub_add_cancel hd.le, Nat.sub_add_cancel (show 1 ≤ l by omega),
        Nat.sub_add_cancel (show 1 ≤ d by omega),sq_nonneg ((d:ℤ)-l)]
    have e' : 2*d*(d-l)*r ≤ l*(l-1) := by
      have e' : 4*(d-l)*r ≤ l-1 := by nlinarith [Nat.sub_add_cancel (show 1 ≤ l by omega), Nat.mul_le_mul_left (d-l) hr]
      nlinarith [Nat.mul_le_mul_left l e',Nat.mul_le_mul_right ((d-l)*r) h1]
    rw [Nat.sub_le_iff_le_add] at e
    nlinarith [Nat.mul_le_mul_right r e]
  apply Nat.le_of_mul_le_mul_right _ (Nat.choose_pos hl)
  rw [mul_assoc,pair_count q d hl,← mul_assoc,mul_right_comm (r+1)]
  exact Nat.mul_le_mul_right _ h

end Cube.Compress

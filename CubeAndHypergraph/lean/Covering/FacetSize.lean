import Covering.StarCover

/-! When few positions are fixed, the number of star patterns absorbs
the cost of a finite palette. -/
open Real
noncomputable section
namespace Cube.Palette
variable {d m l t r q : ℕ}

lemma bin_facet (hm : 3 ≤ m) (h : 2*q*m ≤ d) (hd : m ≤ d) :
    d^3 * q^m ≤ 216*q^3*d.choose m := by
  have h0 : m^3 ≤ 216*2^(m-3) := by
    apply (bin_lower hm).trans
    apply (Nat.mul_le_mul_left _ (Nat.choose_le_two_pow ..)).trans
    rw [show (2:ℕ)^m = 2^3 * 2^(m-3) by rw [← pow_add,Nat.add_sub_of_le hm]]
    exact le_of_eq (by ring)
  have h1 : m^m*q^m ≤ 216*q^3*d^(m-3) := by
    rw [show m^m = m^3*m^(m-3) by rw [← pow_add,Nat.add_sub_of_le hm],
      show q^m = q^3*q^(m-3) by rw [← pow_add,Nat.add_sub_of_le hm]]
    apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h0)).trans
    apply le_trans _ (Nat.mul_le_mul_left (216*q^3) (Nat.pow_le_pow_left h _))
    simp only [mul_pow]
    exact le_of_eq (by ring)
  apply Nat.le_of_mul_le_mul_right _ (show 0 < d^(m-3) from Nat.pow_pos (by omega))
  have he := Nat.mul_le_mul_right (q^m) (bin_lower hd)
  have ht := Nat.mul_le_mul_right (d.choose m) h1
  rw [mul_right_comm,← pow_add,Nat.add_sub_of_le hm]
  apply he.trans
  rw [mul_right_comm (m^m)]
  exact ht.trans (le_of_eq (by ring))

lemma budget_facet (hr : 64 ≤ r) (hq : 2 ≤ q) (hl : l < d)
    (hd : scale r q^13 ≤ d) (hm : scale r q*(d-l) < d)
    (ht : scale r q^9*d^2 ≤ t) (hk : d.choose l < 4*r*t) :
    scale r q^5*d^2*q^(d-l) ≤ t := by
  have hB := scale_min hr hq
  have hr' := scale_r hq r
  have hq' := scale_q hr q
  by_cases h : d-l < 3
  · apply le_trans _ ht
    rw [mul_right_comm]
    apply Nat.mul_le_mul_right
    apply (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left hq' _ : q^(d-l) ≤ _).trans
      (Nat.pow_le_pow_right (show 0 < scale r q by omega) (show d-l ≤ 4 by omega)))).trans
    rw [← pow_add]
  have hx : 2*q*(d-l) ≤ d :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega : 2 ≤ r))).trans hm.le
  have he := bin_facet (le_of_not_gt h) hx (Nat.sub_le ..)
  rw [Nat.choose_symm hl.le] at he
  have hb : (216*q^3)*(4*r)*scale r q^5 ≤ d := by
    apply le_trans _ hd
    have hh : 216 ≤ scale r q^2 := (by decide : 216 ≤ 128^2).trans (Nat.pow_le_pow_left hB 2)
    apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul hh (Nat.pow_le_pow_left hq' 3))
      (Nat.mul_le_mul (by omega : 4 ≤ scale r q) hr'))).trans
    rw [← pow_add,← sq,← pow_add,← pow_add]
    exact Nat.pow_le_pow_right (by omega) (by decide)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < d by omega)
  calc
    _ = scale r q^5*(d^3*q^(d-l)) := by ring
    _ ≤ scale r q^5*(216*q^3*(4*r*t)) :=
      Nat.mul_le_mul_left _ (he.trans (Nat.mul_le_mul_left _ hk.le))
    _ = 216*q^3*(4*r)*scale r q^5*t := by ring
    _ ≤ d*t := Nat.mul_le_mul_right _ hb

end Cube.Palette

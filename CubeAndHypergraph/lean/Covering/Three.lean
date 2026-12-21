import Covering.Relative

/-! Three anchors suffice throughout the sparse range where m is at
least d/(rq). The powers in the numerical hypotheses are convenient
sufficient conditions. -/
open Real
noncomputable section
namespace Cube
variable {n m j : ℕ}

lemma bin_ratio (hm : m ≤ n) (hj : j ≤ m) :
    n^j * m.choose j ≤ m^j * n.choose j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h : n*(m-j) ≤ m*(n-j) := by
      apply le_of_add_le_add_right (a := n*j)
      rw [← mul_add,Nat.sub_add_cancel (by omega)]
      have e : m*(n-j)+m*j = m*n := by rw [← mul_add,Nat.sub_add_cancel (by omega)]
      nlinarith [Nat.mul_le_mul_right j hm]
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos j)
    rw [mul_assoc,Nat.choose_succ_right_eq,mul_assoc (m^(j+1)),Nat.choose_succ_right_eq,
      pow_succ,pow_succ]
    have hh := Nat.mul_le_mul (ih (by omega)) h
    exact (le_of_eq (by ring)).trans (hh.trans (le_of_eq (by ring)))

lemma bin_lower (hm : m ≤ n) : n^m ≤ m^m*n.choose m := by
  simpa using bin_ratio hm (le_refl m)

variable {r q d l t : ℕ}

lemma three_weight (hr : 64 ≤ r) (hq : 2 ≤ q) (hm : 16 ≤ m) (hd : d ≤ scale r q*m)
    (j : ℕ) : weight q d 3 (m/4) j ≤ (scale r q:ℝ)^6 := by
  unfold weight; split
  next hj =>
    have hj' : 3 ≤ j := by omega
    rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.choose_pos hj'))]
    have he : 3*(d*(q-1)) ≤ scale r q^2*j := by
      calc
        _ ≤ 3*(scale r q*(8*j)*q) := by
          gcongr
          · exact hd.trans (Nat.mul_le_mul_left _ (by omega))
          omega
        _ = (24*q)*(scale r q*j) := by ring
        _ ≤ (scale r q)*(scale r q*j) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega : 24 ≤ r))
        _ = _ := by ring
    have hb : d.choose 3 * (q-1)^3 ≤ scale r q^6*j.choose 3 := by
      apply le_trans (Nat.mul_le_mul_right _ (Nat.choose_le_pow _ _))
      apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 3^3)
      have hh := Nat.pow_le_pow_left he 3
      have hz := Nat.mul_le_mul_left (scale r q^6) (bin_lower hj')
      rw [mul_pow,mul_pow,mul_pow,← pow_mul] at hh
      rw [mul_left_comm] at hz
      exact hh.trans hz
    exact_mod_cast hb
  positivity

lemma anchor_mass (hr : 64 ≤ r) (hq : 2 ≤ q) (hm : scale r q^13 ≤ m) :
    4*r*(scale r q^11*m^2) ≤ m.choose 3*(q-1)^3 := by
  have hB := scale_min hr hq
  have hb : scale r q ≤ m := (Nat.le_pow (by decide : 0 < 13)).trans hm
  have hx : 108*r*scale r q^11 ≤ m := by
    apply le_trans _ hm
    apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul
      (show 108 ≤ scale r q by omega) (scale_r hq r))).trans
    exact le_of_eq (by ring)
  have hp : 0 < (q-1)^3 := Nat.pow_pos (by omega)
  apply le_trans _ (Nat.le_mul_of_pos_right _ hp)
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 3^3)
  apply le_trans _ (bin_lower (by omega : 3 ≤ m))
  have hh := Nat.mul_le_mul_right (m^2) hx
  apply le_trans _ (hh.trans (le_of_eq (by ring)))
  exact le_of_eq (by ring)

lemma dirty_mass (hr : 64 ≤ r) (hq : 2 ≤ q) (hm : scale r q^13 ≤ m) :
    8*(m+1)*r*(scale r q^11*m^2) ≤ q^m := by
  have hB := scale_min hr hq
  have hb : scale r q ≤ m := (Nat.le_pow (by decide : 0 < 13)).trans hm
  have hx : 50000*r*scale r q^11 ≤ m^2 := by
    have hf : 50000 ≤ scale r q^3 :=
      le_trans (by decide : 50000 ≤ 128^3) (Nat.pow_le_pow_left hB 3)
    apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul hf (scale_r hq r))).trans
    apply le_trans _ (Nat.pow_le_pow_left hm 2)
    rw [← pow_succ,← pow_add,← pow_mul]
    exact Nat.pow_le_pow_right (by omega) (by decide)
  apply le_trans _ ((Nat.choose_le_two_pow m 5).trans (Nat.pow_le_pow_left hq m))
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 5^5)
  apply le_trans _ (bin_lower (by omega : 5 ≤ m))
  calc
    _ ≤ 5^5*(8*(2*m)*r*(scale r q^11*m^2)) := by gcongr; omega
    _ = 50000*r*scale r q^11*m^3 := by ring
    _ ≤ m^2*m^3 := Nat.mul_le_mul_right _ hx
    _ = _ := by ring

variable [NeZero q]

theorem three (hr : 64 ≤ r) (hq : 2 ≤ q) (hl : l < d)
    (ht : scale r q^9*d^2 ≤ t) (hu : t ≤ number q d l)
    (hm : scale r q^13 ≤ d-l) (hd : d ≤ scale r q*(d-l))
    (hs : t ≤ d.choose l * (scale r q^11*(d-l)^2)) :
    affordable (Fin n) q d l t ((1+9*err r)*frac q d l t) := by
  have hB := scale_min hr hq
  have hb : scale r q ≤ d-l := (Nat.le_pow (by decide : 0 < 13)).trans hm
  refine sparse hr hq hl ht hu (by omega : 3 ≤ (d-l)/4) ?_ (Or.inr ?_)
    (three_weight hr hq (by omega) hd) ?_
  · rw [size_eq hl.le (by omega)]
    apply (Nat.mul_le_mul_left _ hs).trans
    rw [mul_left_comm,mul_assoc (d.choose l)]
    exact Nat.mul_le_mul_left _ (anchor_mass hr hq hm)
  · apply (Nat.mul_le_mul_left _ hs).trans
    rw [mul_left_comm,number]
    exact Nat.mul_le_mul_left _ (dirty_mass hr hq hm)
  apply le_trans _ (high_mass hq hl)
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  apply sub_le_sub_left
  have hr' : (0:ℝ) < r := Nat.cast_pos.mpr (by omega)
  have hd' : (0:ℝ) < (d-l:ℕ) := Nat.cast_pos.mpr (by omega)
  rw [err,div_le_div_iff₀ hd' hr',one_mul]
  have hh : 16*r ≤ d-l := by
    apply le_trans _ hm
    apply (Nat.mul_le_mul (by omega : 16 ≤ scale r q) (scale_r hq r)).trans
    rw [← sq]
    exact Nat.pow_le_pow_right (by omega) (by decide)
  exact_mod_cast hh

end Cube

import Covering.Three
import Covering.PowerSteps

/-! Choosing the palette and the lower perfect power. All comparisons
in this file use natural numbers, including both endpoints. -/
namespace Cube.Code
variable {d q L z b : ℕ}

lemma exponent_choice (hz : d^12 < z) :
    ∃ L, d^4 ≤ L ∧ L^3 < z ∧ z ≤ (L+1)^3 := by
  have hp : 0 < z := by omega
  have h : ∃ L, z ≤ (L+1)^3 := ⟨z,(Nat.le_succ _).trans
    (Nat.le_self_pow (by decide : 3 ≠ 0) _)⟩
  let L := Nat.find h
  have e : L^3 < z := by
    by_cases hl : L=0
    · simpa [hl] using hp
    have u : (L-1+1)^3 < z := lt_of_not_ge (Nat.find_min h (show L-1 < L by omega))
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ L)] at u
  refine ⟨L,?_,e,Nat.find_spec h⟩
  by_contra! hd
  have he := (show z ≤ (L+1)^3 from Nat.find_spec h).trans (Nat.pow_le_pow_left hd _)
  rw [← pow_mul] at he
  exact (Nat.not_le_of_lt hz) he

lemma palette_size (hd : 64 ≤ d) (hl : d^4 ≤ L) (hz : z ≤ (L+1)^3) :
    24336*d^10*z ≤ 2^L := by
  have h : 64^4 ≤ L := (Nat.pow_le_pow_left hd _).trans hl
  have hp : 8 ≤ L := by omega
  have ln : d^10 ≤ L^3 := calc
    _ ≤ d^(4*3) := Nat.pow_le_pow_right (by omega) (by decide)
    _ = (d^4)^3 := pow_mul ..
    _ ≤ _ := Nat.pow_le_pow_left hl _
  have zn : z ≤ (2*L)^3 := hz.trans (Nat.pow_le_pow_left (by omega) _)
  have e : L^8 ≤ 8^8*2^L := (bin_lower hp).trans (Nat.mul_le_mul_left _ (Nat.choose_le_two_pow ..))
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 8^8)
  apply le_trans _ e
  have hh : 8^8*24336*8 ≤ L^2 := (by decide : 8^8*24336*8 ≤ (64^4)^2).trans
    (Nat.pow_le_pow_left h _)
  calc
    _ ≤ 8^8*(24336*(L^3)*(2*L)^3) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ ln) zn)
    _ = (8^8*24336*8)*L^6 := by ring
    _ ≤ L^2*L^6 := Nat.mul_le_mul_right _ hh
    _ = _ := by ring

lemma fits (hd : 64 ≤ d) (hl : d^4 ≤ L) (hz : L^3 < digits q) (hq : 2 ≤ q) :
    d^4*(L^4)^L ≤ q := by
  have dp : d ≤ L := (Nat.le_self_pow (by decide : 4 ≠ 0) _).trans hl
  have lp : 1 ≤ L := by omega
  have u : L*(4*L+1) ≤ L^3 := by
    rw [show L^3 = L*L^2 by ring]
    apply Nat.mul_le_mul_left
    nlinarith
  have hn : L^3 ≤ Nat.log 2 q := by unfold digits at hz; omega
  calc
    _ ≤ L*(L^4)^L := Nat.mul_le_mul_right _ hl
    _ = L^(4*L+1) := by rw [pow_succ' L (4*L),pow_mul]
    _ ≤ (2^L)^(4*L+1) := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
    _ = 2^(L*(4*L+1)) := (pow_mul ..).symm
    _ ≤ 2^Nat.log 2 q := Nat.pow_le_pow_right (by decide) (u.trans hn)
    _ ≤ q := Nat.pow_log_le_self 2 (by omega)

lemma lower_power_at {c : ℕ} (hc : 0 < c) (hd : 0 < d) (hl : 0 < L) (hh : d^4*c^L ≤ q) :
    ∃ b, c ≤ b ∧ d^4*b^L ≤ q ∧ q < d^4*(b+1)^L := by
  have h : ∃ b, q < d^4*(b+1)^L :=
    ⟨q,(Nat.lt_succ_self q).trans_le ((Nat.le_self_pow hl.ne' _).trans
      (Nat.le_mul_of_pos_left _ (by positivity)))⟩
  let b := Nat.find h
  have hi : q < d^4*(b+1)^L := Nat.find_spec h
  have e : c ≤ b := by
    by_contra! hb
    exact (Nat.not_le_of_lt hi) ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb L)).trans hh)
  refine ⟨b,e,?_,hi⟩
  have bp : 0 < b := lt_of_lt_of_le hc e
  have u : d^4*(b-1+1)^L ≤ q := le_of_not_gt (Nat.find_min h (show b-1 < b by omega))
  rwa [Nat.sub_add_cancel bp] at u

lemma lower_power (hd : 0 < d) (hl : 0 < L) (hh : d^4*(L^4)^L ≤ q) :
    ∃ b, L^4 ≤ b ∧ d^4*b^L ≤ q ∧ q < d^4*(b+1)^L := by
  exact lower_power_at (by positivity) hd hl hh

end Cube.Code

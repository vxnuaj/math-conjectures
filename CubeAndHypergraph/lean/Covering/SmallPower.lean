import Covering.CodeRound

/-! A shorter exponent suffices when the colors come from the base
cell. The lower bound on d is chosen for simplicity. -/
noncomputable section
namespace Cube.Code
variable {q d m r : ℕ}

def length (d : ℕ) := 4*digits d

lemma logarithmic (hd : 2^100 ≤ d) :
    length d * (length d + 1) ≤ d := by
  let s := Nat.log 2 d
  have hs : 100 ≤ s := Nat.le_log_of_pow_le (by decide) hd
  have e : s^4 ≤ 4^4 * d :=
    (bin_lower (show 4 ≤ s by omega)).trans (Nat.mul_le_mul_left _
      ((Nat.choose_le_two_pow ..).trans (Nat.pow_log_le_self _ (by omega))))
  have hl : length d + 1 ≤ 5*s := by unfold length digits; unfold s at *; omega
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 4^4)
  apply le_trans _ e
  calc
    _ ≤ 4^4 * (5*s * (5*s)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) hl)
    _ = (4^4 * 25) * s^2 := by ring
    _ ≤ s^2*s^2 := Nat.mul_le_mul_right _ (by nlinarith)
    _ = _ := by ring

lemma power_bits (d : ℕ) : d^4 < 2^length d := by
  have he : d < 2^digits d := Nat.lt_pow_succ_log_self (by decide) _
  rw [length,mul_comm,pow_mul]
  exact Nat.pow_lt_pow_left he (by decide)

lemma base_digits (hd : 2^100 ≤ d) : digits (d^4) ≤ d := by
  have hp : 0 < d := by omega
  exact (Nat.log_lt_of_lt_pow (by positivity) (power_bits d)).trans_le
    ((Nat.le_mul_of_pos_right _ (by omega)).trans (logarithmic hd))

lemma parameters_short (hr : 64 ≤ r) (hdr : r ≤ d) (hd : 2^100 ≤ d)
    (hz : d < digits q) (hq : 2 ≤ q) (hm : m ≤ d) :
    ∃ L b, 0 < L ∧ 0 < b ∧ d^4 ≤ 2^L ∧ d^4*b^L ≤ q ∧
      (q:ℝ)^m / ((d:ℝ)^4*b^L)^m ≤ 1+2*err r := by
  have hL := logarithmic hd
  have lp : 0 < length d := by unfold length digits; omega
  have hd' : 0 < d := by omega
  have hs : length d ≤ d := by
    exact (Nat.le_mul_of_pos_right _ (by omega)).trans hL
  have h : d^4*(d^4)^length d ≤ q := by
    rw [← pow_succ']
    have hz' : d ≤ Nat.log 2 q := by unfold digits at hz; omega
    apply (Nat.pow_le_pow_left (power_bits d).le (length d+1)).trans
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right (by decide) (hL.trans hz')).trans
      (Nat.pow_log_le_self _ (by omega))
  obtain ⟨b,hb,hl,hu⟩ := lower_power_at (by positivity) hd' lp h
  have bp : 0 < b := lt_of_lt_of_le (by positivity) hb
  have he : length d*m*r ≤ b := by
    apply (Nat.mul_le_mul (Nat.mul_le_mul hs hm) hdr).trans
    rw [show d*d*d = d^3 by ring]
    exact (Nat.pow_le_pow_right hd' (by decide : 3 ≤ 4)).trans hb
  exact ⟨length d,b,lp,bp,(power_bits _).le,hl,round_control hr hd' bp he hu⟩

end Cube.Code

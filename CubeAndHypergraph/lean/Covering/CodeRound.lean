import Covering.CodeSize

/-! A perfect power approximation with loss controlled even after
raising the alphabet ratio to the codimension. -/
noncomputable section
open Real
namespace Cube.Code
variable {q d L b m R : ℕ}

lemma round_control (hr : 64 ≤ R) (dp : 0 < d) (bp : 0 < b)
    (e : L*m*R ≤ b) (hq : q < d^4*(b+1)^L) :
    (q:ℝ)^m / ((d:ℝ)^4*b^L)^m ≤ 1+2*err R := by
  have rr : 0 < R := by omega
  have hv : (↑(L*m:ℕ):ℝ)*(1/b) ≤ err R := by
    rw [err,mul_one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact_mod_cast e
  have hh : (q:ℝ)/((d:ℝ)^4*b^L) ≤ (1/(b:ℝ)+1)^L := by
    rw [div_le_iff₀ (by positivity)]
    have h : (q:ℝ) ≤ (d:ℝ)^4*(b+1:ℝ)^L := by exact_mod_cast hq.le
    apply h.trans_eq
    rw [mul_left_comm,← mul_pow,add_mul,div_mul_cancel₀ _ (by positivity),one_mul,add_comm (1:ℝ)]
  have hp := err_pos hr
  have he := err_low hr
  rw [← div_pow]
  apply (pow_le_pow_left₀ (by positivity) hh m).trans
  rw [← pow_mul]
  apply (pow_le_pow_left₀ (by positivity) (add_one_le_exp (1/(b:ℝ))) _).trans
  rw [← exp_nat_mul]
  apply (exp_le_exp.mpr hv).trans
  apply (exp_bound_div_one_sub_of_interval hp.le (by linarith)).trans
  rw [div_le_iff₀ (by linarith)]
  nlinarith

lemma round_bound (hr : 64 ≤ R) (hd : R ≤ d) (hl : d^4 ≤ L) (hb : L^4 ≤ b)
    (hm : m ≤ d) (hq : q < d^4*(b+1)^L) :
    (q:ℝ)^m / ((d:ℝ)^4*b^L)^m ≤ 1+2*err R := by
  have dp : 0 < d := by omega
  have dl : d ≤ L := (Nat.le_self_pow (by decide : 4 ≠ 0) d).trans hl
  have lp : 0 < L := by omega
  have bp : 0 < b := lt_of_lt_of_le (by positivity) hb
  have e : L*m*R ≤ b :=
    (Nat.mul_le_mul (Nat.mul_le_mul_left L (hm.trans dl)) (hd.trans dl)).trans
      ((show L*L*L = L^3 by ring).le.trans ((Nat.pow_le_pow_right lp (by decide : 3 ≤ 4)).trans hb))
  exact round_control hr dp bp e hq

lemma parameters (hr : 64 ≤ R) (hd : R ≤ d) (hq : 2 ≤ q) (hz : d^12 < digits q)
    (hm : m ≤ d) :
    ∃ L b, 0 < L ∧ 0 < b ∧ 24336*d^10*digits q ≤ 2^L ∧ d^4*b^L ≤ q ∧
      (q:ℝ)^m / ((d:ℝ)^4*b^L)^m ≤ 1+2*err R := by
  obtain ⟨L,h1,h2,h3⟩ := exponent_choice hz
  have dp : 0 < d := by omega
  have lp : 0 < L := lt_of_lt_of_le (by positivity) h1
  obtain ⟨b,hb,hl,hu⟩ := lower_power dp lp (fits (hr.trans hd) h1 h2 hq)
  exact ⟨L,b,lp,lt_of_lt_of_le (by positivity) hb,palette_size (hr.trans hd) h1 h3,hl,
    round_bound hr hd h1 hb hm hu⟩

end Cube.Code

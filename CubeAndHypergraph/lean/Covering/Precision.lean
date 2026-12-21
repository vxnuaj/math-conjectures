import Covering.High

/-! Finite error parameters for the cube theorem. -/
open Real
noncomputable section
namespace Cube

def err (r : ℕ) : ℝ := 1/r
def frac (q d l t : ℕ) : ℝ := t / (number q d l : ℝ)
def scale (r q : ℕ) := r*q

variable {r q d l t h b n : ℕ}

lemma err_pos (hr : 64 ≤ r) : 0 < err r := by
  have : 0 < r := by omega
  unfold err; positivity

lemma err_low (hr : 64 ≤ r) : err r ≤ 1/64 := by
  exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hr)

lemma scale_r (hq : 2 ≤ q) (r) : r ≤ scale r q := Nat.le_mul_of_pos_right _ (by omega)
lemma scale_q (hr : 64 ≤ r) (q) : q ≤ scale r q := Nat.le_mul_of_pos_left _ (by omega)
lemma scale_min (hr : 64 ≤ r) (hq : 2 ≤ q) : 128 ≤ scale r q :=
  (Nat.mul_le_mul hr hq : 64*2 ≤ _)

lemma scale_pos (hr : 64 ≤ r) (hq : 2 ≤ q) : 0 < scale r q :=
  (show 0 < 128 by decide).trans_le (scale_min hr hq)

lemma frac_nn : 0 ≤ frac q d l t := by unfold frac; positivity

lemma frac_zero (q d t : ℕ) : frac q d 0 t = (t:ℝ)/(q:ℝ)^d := by
  rw [frac,num_zero,Nat.cast_pow]

lemma test_scale (hr : 64 ≤ r) (hq : 2 ≤ q) (hd : 0 < d) (h : ℕ) :
    tests q d h (r*d) (reserve q d) + reserve q d ≤ scale r q*d^2 := by
  have hz : digits q ≤ q := Nat.log_lt_self _ (by omega)
  have hk : r + 3 * digits q + 3 ≤ scale r q := by
    rw [scale]
    nlinarith
  unfold tests reserve
  change (r*d+d+d*(digits q+1)+digits q)*(d-h)+d*(digits q+1) ≤ _
  apply (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.sub_le d h)) _).trans
  apply le_trans _ (Nat.mul_le_mul_right (d^2) hk)
  have h : d ≤ d^2 := by nlinarith
  nlinarith [Nat.mul_le_mul_left (2*digits q+1) h]

lemma many_r (_hr : 64 ≤ r) (hq : 2 ≤ q) (hd : 0 < d) (ht : scale r q^9*d^2 ≤ t) :
    2*r ≤ t := by
  have he : 2*r ≤ scale r q := by rw [mul_comm]; exact Nat.mul_le_mul_left _ hq
  exact he.trans ((Nat.le_pow (by decide : 0 < 9)).trans
    ((Nat.le_mul_of_pos_right _ (by positivity)).trans ht))

lemma freq (hr : 64 ≤ r) (ht : 2*r ≤ t) : 2 ≤ err r * (t:ℝ) := by
  have h : (0:ℝ) < r := Nat.cast_pos.mpr (by omega)
  rw [err,div_mul_eq_mul_div,one_mul,le_div_iff₀ h]
  exact_mod_cast ht

lemma enough_cost {e H t : ℝ} (he : 0 ≤ e) (he' : e ≤ 1/64) (_hh : 0 ≤ H)
    (ht : 0 ≤ t) (hs : 4*t ≤ e*H) :
    H * (t*(1+e/4)) ≤ (H+1-t)*((1+e)*t) := by
  have hu : 1+e ≤ 2 := by linarith
  have h : H*(1+e/4) ≤ (H+1-t)*(1+e) := by
    nlinarith [mul_le_mul_of_nonneg_left hu ht,mul_nonneg he _hh]
  linarith [mul_le_mul_of_nonneg_right h ht]

lemma pay_slack {e : ℝ} (_he : 0 ≤ e) (he' : e ≤ 1/64) :
    e^2+e*(1+e) ≤ (1-e)*e*(1+6*e)*(1-e) := by
  have he2 := mul_le_mul_of_nonneg_left he' (sq_nonneg e)
  nlinarith [sq_nonneg e,sq_nonneg (e^2)]

variable [NeZero q]
lemma frac_mul (hl : l ≤ d) : frac q d l t * number q d l = (t:ℝ) :=
  div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (number_pos hl).ne')

lemma scale_tail (hr : 64 ≤ r) (hq : 2 ≤ q) (hd : 0 < d) (hl : l ≤ d)
    (ht : scale r q^9*d^2 ≤ t)
    (hm : (1-err r)*number q d l ≤ tail q d l b) (h : ℕ) :
    2^tests q d h (r*d) (reserve q d) *
      failBound (err r) ((1+err r)*t) ((1+6*err r)*frac q d l t)
        ((scale r q:ℝ)^6) (tail q d l b) ≤ 1/2^reserve q d := by
  have hB : 0 < scale r q := scale_pos hr hq
  have he := err_pos hr
  have he' := err_low hr
  apply fail_le _ (by positivity)
  let J := tests q d h (r*d) (reserve q d) + reserve q d
  have hJ : ((J:ℝ) * log 2) * (scale r q:ℝ)^6 ≤ err r^2*t := by
    have hx : J*r^2*scale r q^6 ≤ t := by
      apply le_trans _ ht
      apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul
        (test_scale hr hq hd h) (Nat.pow_le_pow_left (scale_r hq r) 2))).trans
      exact le_of_eq (by ring)
    have h0 : (0:ℝ) < r := Nat.cast_pos.mpr (by omega)
    apply le_trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right
      (Nat.cast_nonneg J) (show log 2 ≤ 1 by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]))
        (by positivity))
    have hcast : (J:ℝ)*r^2*(scale r q:ℝ)^6 ≤ t := by exact_mod_cast hx
    unfold err; field_simp; linarith
  refine (add_le_add hJ le_rfl).trans ?_
  have hs := mul_le_mul_of_nonneg_right (pay_slack he.le he') (Nat.cast_nonneg t : (0:ℝ) ≤ t)
  have hv := mul_le_mul_of_nonneg_left hm
    (show 0 ≤ (1-err r)*err r*((1+6*err r)*frac q d l t) from
      mul_nonneg (mul_nonneg (by linarith) he.le) (mul_nonneg (by positivity) frac_nn))
  apply le_trans _ hv
  rw [mul_mul_mul_comm _ _ (1-err r),mul_assoc (1+6*err r),frac_mul hl]
  linarith

end Cube

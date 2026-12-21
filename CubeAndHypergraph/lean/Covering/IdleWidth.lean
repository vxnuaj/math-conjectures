import Covering.IdleSupply

/-! With e long bits the entire layer can be charged at rate 2⁻ᵉ.
Five extra bits per free coordinate suffice for the short sample. -/
open Finset Classical
noncomputable section
namespace Cube.Idle

variable {q d l t w r : ℕ}

lemma small_width (hr : 64 ≤ r) (hd : r ≤ d) (hq : digits q ≤ d) :
    width q d (r*d) (5*d) + reserve q d ≤ 2*r*d^2 := by
  unfold width reserve
  nlinarith [Nat.mul_le_mul_right d hq, Nat.mul_le_mul_right (d^2) hr]

lemma large_width (hr : 64 ≤ r) (hd : r ≤ d) (hq : digits q ≤ d) :
    width q d (r*d) (reserve q d) + reserve q d ≤ 2*r*d^2*d := by
  have h0 := small_width hr hd hq
  have h : reserve q d ≤ 2*d^2 := by
    unfold reserve
    nlinarith [Nat.mul_le_mul_left d hq]
  have h' : 2*r*d^2 + 2*d^2*d ≤ 2*r*d^2*d := by
    have ha : 2*r + 2*d ≤ 2*r*d := by nlinarith
    nlinarith [Nat.mul_le_mul_left (d^2) ha]
  unfold width at *
  nlinarith [Nat.mul_le_mul_right d h]

lemma cap_le (hq : 16 ≤ q) (d l : ℕ) :
    number q d l ≤ 2^(3*d)*cap q d l := by
  have h : q ≤ 2^3*(q/4) := by omega
  have hf := Nat.pow_le_pow_left h (d-l)
  rw [mul_pow,← pow_mul] at hf
  rw [cap,number,number,mul_left_comm]
  exact Nat.mul_le_mul_left _ (hf.trans (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right (by decide) (by omega))))

lemma negligible (hd : r ≤ d) (hq : 16 ≤ q) (l : ℕ) :
    r*d*number q d l ≤ 2^(5*d)*cap q d l := by
  have hd' : d ≤ 2^d := (Nat.lt_two_pow_self).le
  apply (Nat.mul_le_mul (Nat.mul_le_mul (hd.trans hd') hd') (cap_le hq d l)).trans
  rw [← pow_add,← mul_assoc,← pow_add,show d+d+3*d=5*d by omega]

def target (r d t : ℕ) : ℝ := (t:ℝ) + 2*r^2*d^2

lemma width_pay (hr : 64 ≤ r) {a : ℕ} (ha : 1 ≤ a)
    (h : w + reserve q d ≤ 2*r*d^2*a) (t : ℕ) :
    allowance w (reserve q d) t (err r) ≤ (1+err r)*a*target r d t := by
  have he := err_pos hr
  have hr' : (0:ℝ) < r := Nat.cast_pos.mpr (by omega)
  have ha' : (1:ℝ) ≤ a := by exact_mod_cast ha
  have hc : (w:ℝ) + reserve q d ≤ 2*r*d^2*a := by exact_mod_cast h
  rw [allowance,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold err target
  rw [one_div,div_inv_eq_mul]
  nlinarith [mul_le_mul_of_nonneg_right hc hr'.le,mul_le_mul_of_nonneg_right ha' (Nat.cast_nonneg (α:=ℝ) t)]

end Cube.Idle

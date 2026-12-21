import Covering.AdaptiveCode
import Covering.SmallPower
import Covering.UniformPrice

/-! Bridge the two sparse regimes at a fixed fraction of row capacity
and charge both integer roundings even at very small demand. -/
open Finset
noncomputable section
namespace Cube.Idle
variable {q d l t r m u v k : ℕ}

lemma cap_factor (hq : 16 ≤ q) (d l : ℕ) :
    number q d l ≤ 8^(d-l)*cap q d l := by
  have h : q ≤ 8*(q/4) := by omega
  rw [number,cap,number,mul_left_comm,← mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)

lemma small_demand (hq : 16 ≤ q) (h : 16^(d-l)*t ≤ number q d l) :
    t ≤ cap q d l := by
  have hb : 8^(d-l)*t ≤ 16^(d-l)*t := Nat.mul_le_mul_right _
    (Nat.pow_le_pow_left (by decide) _)
  exact Nat.le_of_mul_le_mul_left (hb.trans (h.trans (cap_factor hq d l))) (by positivity)

lemma split_demand (hr : 64 ≤ r) (hd : r ≤ d) (hl : l < d)
    (h : 16^(d-l)*t ≤ number q d l)
    (hh : (number q d l:ℝ) ≤ (1+2*err r)*((number (d^4) d l:ℝ)*k^(d-l))) :
    t ≤ cap (d^4) d l*k^(d-l) := by
  have hx : 16 ≤ d^4 := by exact (show 16 ≤ d by omega).trans (Nat.le_self_pow (by decide) _)
  have h1 : (1:ℝ)+2*err r ≤ 2 := by linarith [err_low hr]
  have h2 : number q d l ≤ 2*(number (d^4) d l*k^(d-l)) := by
    exact_mod_cast hh.trans (mul_le_mul_of_nonneg_right h1 (by positivity))
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 16^(d-l))
  apply (h.trans h2).trans
  apply (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ (cap_factor hx d l))).trans
  rw [← mul_assoc,← mul_assoc,← mul_assoc]
  apply Nat.mul_le_mul_right
  apply Nat.mul_le_mul_right
  have he : 2 ≤ 2^(d-l) := Nat.le_self_pow (by omega) _
  exact (Nat.mul_le_mul_right _ he).trans_eq (by rw [← mul_pow]; rfl)

lemma wide (hd : 64 ≤ d) (hm : 3 ≤ d-l) :
    d^6 ≤ cap (d^4) d l := by
  have h : d^2 ≤ d^4/4 := by
    rw [Nat.le_div_iff_mul_le (by decide)]
    have h2 : 4 ≤ d^2 := by nlinarith
    exact (Nat.mul_le_mul_left _ h2).trans_eq (by ring)
  rw [cap,number]
  apply le_trans _ (Nat.le_mul_of_pos_left _ (Nat.choose_pos (by omega)))
  rw [show d^6=(d^2)^3 by ring]
  exact (Nat.pow_le_pow_left h _).trans (Nat.pow_le_pow_right
    (lt_of_lt_of_le (by positivity : 0 < d^2) h) hm)

lemma target_scale (hr : 64 ≤ r) (hd : 16*r ≤ d) (hm : 3 ≤ d-l)
    (hs : u=t ∧ v=1 ∨ cap (d^4) d l ≤ 2*u ∧
      (u*v)*cap (d^4) d l ≤ t*(cap (d^4) d l+2)) :
    target r d u * v ≤ (1+err r)*(1+2*err r)*target r d t := by
  have he := err_pos hr
  have ht : (t:ℝ) ≤ target r d t := le_add_of_nonneg_right (by positivity)
  have hX := (Nat.cast_nonneg _).trans ht
  rcases hs with ⟨rfl,rfl⟩ | ⟨hu,hc⟩
  · rw [Nat.cast_one,mul_one]
    exact le_mul_of_one_le_left hX (by nlinarith)
  have ha := wide (by omega : 64 ≤ d) hm
  have h6 : (d:ℝ)^6 ≤ 2*u := by exact_mod_cast ha.trans hu
  have h4 : d^4 ≤ cap (d^4) d l :=
    (Nat.pow_le_pow_right (by omega) (by decide : 4 ≤ 6)).trans ha
  have hv := Code.relative hr hd h4 hc
  have hU : target r d u ≤ (1+err r)*u := by
    have hr' : (0:ℝ) < r := Nat.cast_pos.mpr (by omega)
    have hd' : 4*(r:ℝ) ≤ d := by exact_mod_cast (show 4*r ≤ d by omega)
    have hx : 4*(r:ℝ)^3 ≤ (d:ℝ)^4 := by
      have h4' := pow_le_pow_left₀ (by positivity) hd' 3
      have hD : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
      nlinarith only [h4',pow_le_pow_right₀ hD (by decide : 3 ≤ 4),show 0 ≤ (r:ℝ)^3 by positivity]
    rw [target,add_mul,one_mul,add_le_add_iff_left,err,one_div,inv_mul_eq_div,
      le_div_iff₀ hr']
    nlinarith only [h6,mul_le_mul_of_nonneg_right hx (sq_nonneg (d:ℝ))]
  apply (mul_le_mul_of_nonneg_right hU (Nat.cast_nonneg _)).trans
  rw [mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hv.trans
    (mul_le_mul_of_nonneg_left ht (by positivity))) (by positivity)

end Cube.Idle

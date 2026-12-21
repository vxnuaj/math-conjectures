import Covering.IdleDemand

/-! A sparse finite bound, uniform in the ambient dimension and for
alphabets of at most d binary digits. -/
open Finset Classical
noncomputable section
namespace Cube.Idle
variable {q d l r t : ℕ} {g : Bool}

lemma secondary_cost (hr : 64 ≤ r) (hd : r ≤ d) (hq : 16 ≤ q)
    (hl : l ≤ d) (t : ℕ) :
    secondary q d l t r / 2^(5*d) * number q d l ≤ 2*err r*target r d t := by
  have he := err_pos hr
  have hu := err_low hr
  have hp : (0:ℝ) < cap q d l := Nat.cast_pos.mpr (cap_pos hq hl)
  have hX : 0 ≤ target r d t := by unfold target; positivity
  have h : ((d:ℝ)*number q d l) / (2^(5*d)*cap q d l) ≤ err r := by
    have hr' : (0:ℝ) < r := Nat.cast_pos.mpr (by omega)
    rw [err,div_le_div_iff₀ (by positivity) hr',one_mul,mul_comm _ (r:ℝ),← mul_assoc]
    exact_mod_cast negligible hd hq l
  calc
    _ = (1+err r)*(((d:ℝ)*number q d l) / (2^(5*d)*cap q d l))*target r d t := by
      unfold secondary
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul (by linarith) h (by positivity) (by norm_num)) hX

lemma expense (hr : 64 ≤ r) (hd : r ≤ d) (hq : 16 ≤ q)
    (hl : l ≤ d) (t : ℕ) :
    price (primary q d l t r) (secondary q d l t r) (5*d) (reserve q d) *
      number q d l ≤ (1+6*err r)*target r d t := by
  have hr' : (64:ℝ) ≤ r := by exact_mod_cast hr
  have hd' : (64:ℝ) ≤ d := by exact_mod_cast hr.trans hd
  haveI : NeZero q := ⟨by omega⟩
  have hn : (0:ℝ) < number q d l := Nat.cast_pos.mpr (number_pos hl)
  have hr'' : (0:ℝ) < r := by linarith
  have h : 3 ≤ err r*target r d t := by
    rw [err,one_div,inv_mul_eq_div,le_div_iff₀ hr'',target]
    have h1 : (1:ℝ) ≤ (d:ℝ)^2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg (r:ℝ))]
  have hh : 3/(2:ℝ)^reserve q d * number q d l ≤ 3 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast number_le q d l) (by norm_num)
  rw [price,add_mul,add_mul,primary,div_mul_cancel₀ _ hn.ne']
  linarith only [hh,h,secondary_cost hr hd hq hl t]

lemma affords.mono {I : Type} [Fintype I] [DecidableEq I] [NeZero q] {p p' : ℝ}
    (h : affords I q d l t g p) (hp : p ≤ p') : affords I q d l t g p' := by
  obtain ⟨S,hS,hs,hc⟩ := h
  exact ⟨S,hS,hs,hc.trans (mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg _))⟩

theorem sparse (I : Type) [Fintype I] [DecidableEq I] [NeZero q]
    (hr : 64 ≤ r) (hd : r ≤ d) (hq : 16 ≤ q) (hz : digits q ≤ d)
    (hl : l ≤ d) (hg : g = true → r*d^2 ≤ q) (ht : t ≤ cap q d l) :
    affords I q d l t g ((1+8*err r)*target r d t / number q d l) := by
  have he := err_pos hr
  have hu := err_low hr
  have hr' : 0 < r := by omega
  have hd' : 0 < d := by omega
  have hn : (0:ℝ) < number q d l := Nat.cast_pos.mpr (number_pos hl)
  apply (assemble (by positivity) (first I hr hd hz hl hg ht)
    (second I hr hd hq hz hl hg ht)).mono
  have h : (d:ℝ) / ((r*d:ℕ):ℝ) = err r := by
    rw [Nat.cast_mul,err]; field_simp
  rw [h,le_div_iff₀ hn,mul_assoc]
  apply (mul_le_mul_of_nonneg_left (expense hr hd hq hl t) (by positivity)).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by nlinarith) (by unfold target; positivity)

end Cube.Idle

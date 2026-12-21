import Covering.RareLift
import Covering.UniformThreshold

/-! A subquadratic scale as soon as the alphabet grows. -/
noncomputable section
open Real
namespace Cube.Rare
open Compress
variable {q a d b r l n t : ℕ}

def base (q d : ℕ) : ℝ := (d:ℝ)^2/q + d*log d

lemma cost_bound (hr : 64 ≤ r) (hd : 16*r ≤ d) (hq : 4 ≤ q)
    (ha : a < 4*d^6) (hb : b*q ≤ 2*r*d) (t : ℕ) :
    cost r a d b t ≤ (t:ℝ)+4*(r:ℝ)^3*base q d := by
  have h1 : (64:ℝ) ≤ r := by exact_mod_cast hr
  have h2 : 0 < (q:ℝ) := Nat.cast_pos.mpr (by omega)
  have h3 : 1 ≤ (d:ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
  have hh : (b:ℝ) ≤ 2*r*d/q := by rw [le_div_iff₀ h2]; exact_mod_cast hb
  have hl : 2+(logSize a d:ℝ) ≤ 2*r*log d :=
    (log_bound (by omega) ha).trans
      (mul_le_mul_of_nonneg_right (by linarith) (log_nonneg h3))
  have hs : (b:ℝ)+2+logSize a d ≤ 2*r*d/q + 2*r*log d := by linarith only [hh,hl]
  unfold cost base
  apply add_le_add le_rfl
  apply (mul_le_mul_of_nonneg_left hs (by positivity : (0:ℝ) ≤ 2*r^2*d)).trans_eq
  ring

theorem sparse (hr : 64 ≤ r) (hd : 16*r ≤ d) (hq : 4 ≤ q) (hl : l ≤ 1) (hn : d ≤ n)
    (ht : 0 < t) (hc : t ≤ d^3) :
    fee q n d l t ≤ (1+12*err r)*((t:ℝ)+4*r^3*base q d) := by
  have hu : t ≤ number q d l := by
    apply (spare hr hd hl hc).trans
    exact (Nat.pow_le_pow_left (by omega : 2 ≤ q) _).trans
      (Nat.le_mul_of_pos_left _ (Nat.choose_pos (by omega)))
  have he := err_pos hr
  obtain ⟨a,b,ha,hb,h⟩ := reduce_fee hr hd hq hl hn ht hu hc
  exact h.trans (mul_le_mul_of_nonneg_left (cost_bound hr hd hq ha hb t) (by positivity))

def threshold (q d l : ℕ) : ℝ :=
  if l ≤ 1 then base q d else ((d-l:ℕ):ℝ)*log d

def constant (r : ℕ) := max (3*Uniform.constant r) (4*r^3)
def beginAt (r : ℕ) := max (Uniform.beginAt r) (max (16*r) (r*Uniform.constant r))

lemma threshold_pos (hq : 2 ≤ q) (hl : l < d) : 0 < threshold q d l := by
  have h : 1 ≤ d := by omega
  have hq' : 0 < q := by omega
  rw [threshold]
  split
  · exact add_pos_of_pos_of_nonneg (by positivity) (mul_nonneg (by positivity)
      (log_nonneg (by exact_mod_cast h)))
  exact mul_pos (Nat.cast_pos.mpr (by omega)) (log_pos (by exact_mod_cast (show 1 < d by omega)))

lemma coarse (hq : 2 ≤ q) (hl : l < d) (h : l ≤ 1 → q < 4) :
    Uniform.threshold d l ≤ 3*threshold q d l := by
  have hp := threshold_pos hq hl
  unfold threshold Uniform.threshold at *
  split
  next hi =>
    have hh : 0 < (q:ℝ) := Nat.cast_pos.mpr (by omega)
    have h' : (q:ℝ) ≤ 3 := by exact_mod_cast (show q ≤ 3 by have := h hi; omega)
    have hs : (d:ℝ)^2 ≤ 3*((d:ℝ)^2/q) := by
      rw [← mul_div_assoc,le_div_iff₀ hh,mul_comm _ (q:ℝ)]
      exact mul_le_mul_of_nonneg_right h' (sq_nonneg _)
    have hn := log_nonneg (by exact_mod_cast (show 1 ≤ d by omega) : (1:ℝ) ≤ d)
    unfold base
    linarith only [hs,mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) hn]
  next hi =>
    rw [if_neg hi] at hp
    linarith

theorem every_demand (hr : 64 ≤ r) (hq : 2 ≤ q) (hl : l < d) (hn : d ≤ n)
    (hd : beginAt r ≤ d) (ht : 0 < t) (hu : t ≤ number q d l) :
    fee q n d l t ≤ (1+18*err r)*((t:ℝ)+constant r*threshold q d l) := by
  have he := err_pos hr
  have hp := threshold_pos hq hl
  obtain ⟨hs,hi,hc⟩ := (show Uniform.beginAt r ≤ d ∧ 16*r ≤ d ∧ r*Uniform.constant r ≤ d by
    simpa only [beginAt,max_le_iff] using hd)
  have hx : (0:ℝ) ≤ 1+18*err r := by positivity
  by_cases h : l ≤ 1 ∧ 4 ≤ q
  · obtain ⟨hl',hq'⟩ := h
    rw [threshold,if_pos hl'] at hp ⊢
    by_cases hh : t ≤ d^3
    · apply (sparse hr hi hq' hl' hn ht hh).trans
      have ha : 4*(r:ℝ)^3 ≤ constant r := by
        exact_mod_cast (show 4*r^3 ≤ constant r from le_max_right ..)
      exact mul_le_mul (by linarith)
        (add_le_add le_rfl (mul_le_mul_of_nonneg_right ha hp.le)) (by positivity) hx
    apply (Uniform.every_demand hr hq hl hn hs ht hu).trans
    rw [Uniform.threshold,if_pos hl']
    have ha : (r:ℝ)*((Uniform.constant r:ℝ)*d^2) ≤ t := by
      rw [← mul_assoc]
      exact_mod_cast ((Nat.mul_le_mul_right (d^2) hc).trans
        ((pow_succ' d 2).symm.le.trans (le_of_not_ge hh)))
    apply (Uniform.scale_ratio hr ha).trans
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hx
  apply (Uniform.every_demand hr hq hl hn hs ht hu).trans
  have hc' : (Uniform.constant r:ℝ)*Uniform.threshold d l ≤
      (constant r:ℝ)*threshold q d l := by
    apply (mul_le_mul_of_nonneg_left (coarse hq hl (by omega))
      (Nat.cast_nonneg (α:=ℝ) (Uniform.constant r))).trans
    rw [← mul_assoc,mul_comm _ 3]
    exact mul_le_mul_of_nonneg_right
      (by exact_mod_cast (show 3*Uniform.constant r ≤ constant r from le_max_left ..)) hp.le
  have := Uniform.threshold_pos hl
  exact mul_le_mul (by linarith) (add_le_add le_rfl hc') (by positivity) hx

end Cube.Rare

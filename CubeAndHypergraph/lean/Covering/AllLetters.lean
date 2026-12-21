import Covering.IdleLift
import Covering.TileDense
import Covering.AllAlphabets

/-! The vertex and edge cases without restrictions on the alphabet. -/
noncomputable section
open Finset Real
namespace Cube.Uniform
open Compress
variable {n q d l t r : ℕ}

def alphabet (r : ℕ) := 2*r*4096

def fromDim (r : ℕ) := max (max (2^100) (16*r))
  (max (Tiles.cutoff r+4) ((range (alphabet r)).sup (start r)))

def addend (r q : ℕ) := if q < alphabet r then scale r q^9 else 2*r^2

theorem fixed [NeZero q] (hr : 64 ≤ r) (hq : 2 ≤ q)
    (hl : l < d) (hn : d ≤ n) (hd : start r q ≤ d) (hu : t ≤ number q d l) :
    fee q n d l t ≤ (1+11*err r)*((t:ℝ)+(scale r q:ℝ)^9*d^2) := by
  have hN : 0 < (number q d l:ℝ) := Nat.cast_pos.mpr (number_pos hl.le)
  have he := err_pos hr
  rw [fee,mul_comm,← le_div_iff₀ hN,density_bound hn hl.le hu]
  let U := t + scale r q^9*d^2
  by_cases h : U ≤ number q d l
  · apply (finite_sharp hr hq hl hn hd (Nat.le_add_left ..) h).mono (Nat.le_add_right ..)
    rw [frac,← mul_div_assoc]
    simp
  have h' : (number q d l:ℝ) ≤ t+(scale r q:ℝ)^9*d^2 := by
    unfold U at h
    exact_mod_cast (le_of_not_ge h)
  apply (full _ hu).mono le_rfl
  rw [le_div_iff₀ hN,one_mul]
  exact h'.trans (le_mul_of_one_le_left (by positivity) (by linarith))

theorem large [NeZero q] (hr : 64 ≤ r) (hq : alphabet r ≤ q)
    (hd : 16*r ≤ d) (hD : 2^100 ≤ d) (hm : 3 ≤ d-l) (hc : Tiles.cutoff r ≤ d-l)
    (hn : d ≤ n) (ht : 0 < t) (hu : t ≤ number q d l) :
    fee q n d l t ≤ (1+16*err r)*Idle.target r d t := by
  have he := err_pos hr
  have hl : l ≤ d := by omega
  have hN : 0 < (number q d l:ℝ) := Nat.cast_pos.mpr (number_pos hl)
  by_cases h : 16^(d-l)*t ≤ number q d l
  · rw [fee,mul_comm,← le_div_iff₀ hN,density_bound hn hl hu]
    exact Idle.all_sparse hr hd hD (by unfold alphabet at hq; omega) hm hn ht h
  have ha := Tiles.dense hr hq hc hn (le_of_not_ge h) hu
  apply ((fee_le hl).mpr ((density_bound hn hl hu).mpr ha)).trans
  exact mul_le_mul (by linarith) (le_add_of_nonneg_right (by positivity))
    (by positivity) (by positivity)

theorem low_stars (hr : 64 ≤ r) (hq : 2 ≤ q)
    (hl : l ≤ 1) (hn : d ≤ n) (hs : fromDim r ≤ d)
    (ht : 0 < t) (hu : t ≤ number q d l) :
    fee q n d l t ≤ (1+16*err r)*((t:ℝ)+addend r q*(d:ℝ)^2) := by
  haveI : NeZero q := ⟨by omega⟩
  obtain ⟨⟨hD,hd⟩,hc,hf⟩ := (show (2^100 ≤ d ∧ 16*r ≤ d) ∧
      Tiles.cutoff r+4 ≤ d ∧ (range (alphabet r)).sup (start r) ≤ d from
      by simpa only [fromDim,max_le_iff] using hs)
  unfold addend
  split
  next hq' =>
    have h : start r q ≤ d := (Finset.le_sup (f:=start r) (mem_range.mpr hq')).trans hf
    apply (fixed hr hq (by omega) hn h hu).trans
    rw [Nat.cast_pow]
    have he := err_pos hr
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  next hq' =>
    push_cast
    exact large hr (le_of_not_gt hq') hd hD (by omega) (by omega) hn ht hu

end Cube.Uniform

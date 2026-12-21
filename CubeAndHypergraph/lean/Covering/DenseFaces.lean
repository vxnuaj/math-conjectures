import Covering.StarCover
import Covering.PairCap

/-! Additive rounding on each star set and the near-facet end of the
above-cap estimate. Both bounds are independent of the alphabet. -/
noncomputable section
open Real
namespace Cube.Compress
variable {n q d l t r : ℕ} [NeZero q]

theorem dense_faces (hq : 2 ≤ q) (hd : l < d) (hn : d ≤ n) (ht : t ≤ number q d l) :
    density q n d l t ≤ frac q d l t + 13/√((d-l:ℕ):ℝ) := by
  let m := d-l
  let p := frac q d l t
  let s := ⌈p*(q:ℝ)^m⌉₊
  have hp : 0 ≤ p := frac_nn
  have hp' : p ≤ 1 := frac_le hd.le ht
  have hu : s ≤ q^m := by
    rw [show s = ⌈p*(q:ℝ)^m⌉₊ by rfl,Nat.ceil_le,Nat.cast_pow]
    exact mul_le_of_le_one_left (by positivity) hp'
  have hm : 0 < m := Nat.sub_pos_of_lt hd
  have he := dense_vertex hq hm (by unfold m; omega : m ≤ n-l) hu
  apply (density_bound hn hd.le ht).mpr
  apply (he.stars_lift (l := l) (n := n) (d := d)).mono
  · have ha := mul_le_mul_of_nonneg_right (Nat.le_ceil (p*(q:ℝ)^m))
      (Nat.cast_nonneg (d.choose l))
    rw [show p*(q:ℝ)^m*d.choose l = t from frac_split' hd.le,mul_comm _ (d.choose l:ℝ)] at ha
    change (t:ℝ) ≤ d.choose l*(s:ℝ) at ha
    exact_mod_cast ha
  have mp : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have eq : 0 < q := by omega
  have ec : √(m:ℝ) ≤ (q:ℝ)^m := by
    apply le_trans _ (show (m:ℝ) ≤ (q:ℝ)^m by
      exact_mod_cast (Nat.lt_two_pow_self (n := m)).le.trans (Nat.pow_le_pow_left hq m))
    rw [sqrt_le_left mp.le]
    have : (1:ℝ) ≤ m := by exact_mod_cast hm
    nlinarith
  have h1 : (s:ℝ)/(q:ℝ)^m ≤ p + 1/(q:ℝ)^m := by
    rw [div_le_iff₀ (by positivity),add_mul,div_mul_cancel₀ _ (by positivity)]
    exact (Nat.ceil_lt_add_one (by positivity : 0 ≤ p*(q:ℝ)^m)).le
  change (s:ℝ)/(q:ℝ)^m + 12/√(m:ℝ) ≤ p + 13/√(m:ℝ)
  have h2 := one_div_le_one_div_of_le (sqrt_pos.mpr mp) ec
  simp only [div_eq_mul_inv] at h1 h2 ⊢
  linarith

theorem near_cap (hr : 64 ≤ r) (hl : 2 ≤ l) (hd : l < d) (hn : d ≤ n)
    (hu : t ≤ number q d l) (hs : 8*r*(d-l) ≤ d) (ht : number q (d-2) (l-2) ≤ t) :
    density q n d l t ≤ (1+err r)*frac q d l t := by
  have hp : 0 < (number q d l:ℝ) := Nat.cast_pos.mpr (number_pos hd.le)
  have rp : (0:ℝ) < r := Nat.cast_pos.mpr (by omega)
  have h : (r:ℝ)*number q d l ≤ (r+1:ℝ)*t := by
    exact_mod_cast (cap_upper hr q hl hd hs).trans (Nat.mul_le_mul_left _ ht)
  apply (density_bound hn hd.le hu).mpr
  apply (full _ hu).mono le_rfl
  unfold frac err
  field_simp
  linarith

def denseStart (r : ℕ) := (13*r*(r^2+1)^2)^2

theorem dense_cap (hr : 64 ≤ r) (hq : 2 ≤ q) (hd : l < d) (hn : d ≤ n)
    (hu : t ≤ number q d l) (hm : denseStart r ≤ d-l)
    (hp : 1 ≤ frac q d l t*((r:ℝ)^2+1)^2) :
    density q n d l t ≤ (1+err r)*frac q d l t := by
  have rp : (0:ℝ) < r := Nat.cast_pos.mpr (by omega)
  have mp : (0:ℝ) < ↑(d-l:ℕ) := Nat.cast_pos.mpr (by omega)
  have h : 13*r*((r:ℝ)^2+1)^2 ≤ √((d-l:ℕ):ℝ) := by
    rw [le_sqrt (by positivity) (by positivity)]
    exact_mod_cast hm
  apply (dense_faces hq hd hn hu).trans
  rw [add_mul,one_mul]
  apply add_le_add le_rfl
  rw [err,div_le_iff₀ (by positivity)]
  have a : 0 ≤ frac q d l t := frac_nn
  field_simp
  linarith only [mul_le_mul_of_nonneg_left h a,
    mul_le_mul_of_nonneg_left hp (show 0 ≤ (13:ℝ)*r by positivity)]

end Cube.Compress

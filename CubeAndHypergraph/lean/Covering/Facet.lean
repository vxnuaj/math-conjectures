import Covering.FacetSize
import Covering.StarSets

/-! Palette parameters and the covering theorem near a facet. -/
open Finset Real
noncomputable section
namespace Cube
namespace Palette
def repeatCost (r q m : ℕ) := 8*r^2*q^m
def colors (r q d m : ℕ) := repeatCost r q m*d^2

variable {n d m l t r q : ℕ}

lemma log_colors (hr : 64 ≤ r) (hq : 2 ≤ q) (hd : 0 < d) (hm : m ≤ d) :
    log (colors r q d m) ≤ (scale r q:ℝ)^2*d := by
  have h1 : (0:ℝ) < r := Nat.cast_pos.mpr (by omega)
  have h2 : (0:ℝ) < q := Nat.cast_pos.mpr (by omega)
  have h3 : (0:ℝ) < d := Nat.cast_pos.mpr hd
  have hB := scale_min hr hq
  have hB' : (128:ℝ) ≤ scale r q := by exact_mod_cast hB
  have he1 : (r:ℝ) ≤ scale r q := by exact_mod_cast scale_r hq r
  have he2 : (q:ℝ) ≤ scale r q := by exact_mod_cast scale_q hr q
  have he3 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have he4 : (m:ℝ) ≤ d := by exact_mod_cast hm
  unfold colors repeatCost
  push_cast
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow]
  push_cast
  have hb : 8+2*(r:ℝ)+(q:ℝ)+2 ≤ (scale r q:ℝ)^2 := by nlinarith
  have h4 : (m:ℝ)*log q ≤ (d:ℝ)*q :=
    by linarith [mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos h2) (Nat.cast_nonneg m),mul_le_mul_of_nonneg_right he4 h2.le]
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 8),log_le_sub_one_of_pos h1,
    log_le_sub_one_of_pos h3,mul_le_mul_of_nonneg_right hb h3.le,
    mul_le_mul_of_nonneg_left he3 (show (0:ℝ) ≤ 8+2*r by positivity)]

lemma risk_colors {p : ℝ} (hr : 64 ≤ r) (hq : 2 ≤ q) (hd : 0 < d) (hm : m ≤ d)
    (hb : (scale r q:ℝ)^5*d^2 ≤ p) :
    (colors r q d m:ℝ)^d * exp (-(err r^2*p/8)) ≤ err r := by
  have h1 : (0:ℝ) < r := Nat.cast_pos.mpr (by omega)
  have h2 : (0:ℝ) < q := Nat.cast_pos.mpr (by omega)
  have h3 : (0:ℝ) < d := Nat.cast_pos.mpr hd
  have hC : (0:ℝ) < colors r q d m := by
    have hr' : 0 < r := by omega
    have hq' : 0 < q := by omega
    unfold colors repeatCost; positivity
  have hB : (128:ℝ) ≤ scale r q := by exact_mod_cast scale_min hr hq
  have he1 : (r:ℝ) ≤ scale r q := by exact_mod_cast scale_r hq r
  have he2 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hj : log r ≤ (scale r q:ℝ)^2*d^2 :=
    le_trans (by linarith [log_le_sub_one_of_pos h1] : log r ≤ scale r q)
      (by nlinarith [mul_le_mul_of_nonneg_left (one_le_pow₀ (n := 2) he2) (sq_nonneg (scale r q:ℝ))])
  have hk : log r + d*log (colors r q d m) ≤ 2*(scale r q:ℝ)^2*d^2 :=
    by linarith [mul_le_mul_of_nonneg_left (log_colors hr hq hd hm) h3.le]
  have hh : (8*(r:ℝ)^2)*(log r + d*log (colors r q d m)) ≤ p := by
    apply (mul_le_mul_of_nonneg_left hk (show 0 ≤ 8*(r:ℝ)^2 by positivity)).trans
    apply le_trans _ hb
    calc
      _ ≤ 8*(scale r q:ℝ)^2 * (2*(scale r q:ℝ)^2*d^2) := by gcongr
      _ = 16*((scale r q:ℝ)^4*d^2) := by ring
      _ ≤ scale r q*((scale r q:ℝ)^4*d^2) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by ring
  rw [err,le_div_iff₀ h1,← exp_log (show 0 < (colors r q d m:ℝ)^d by positivity),
    log_pow,← exp_add,← exp_log h1,← exp_add,exp_le_one_iff,exp_log h1]
  field_simp; linarith

variable [NeZero q]

theorem near (hr : 64 ≤ r) (hq : 2 ≤ q) (hl : l < d)
    (hd : scale r q^13 ≤ d) (hm : scale r q*(d-l) < d)
    (ht : scale r q^9*d^2 ≤ t) (hu : t ≤ number q d l)
    (hk : d.choose l < 4*r*t) :
    affordable (Fin n) q d l t ((1+4*err r)*frac q d l t) := by
  let p := frac q d l t
  let m := d-l
  let M := repeatCost r q m
  have he := err_pos hr
  have he' := err_low hr
  have hr' : 0 < r := by omega
  have hq' : 0 < q := by omega
  have hd' : 0 < d := by omega
  have hp : 0 ≤ p := frac_nn
  by_cases h : p ≤ 1-err r
  · have hrp : (0:ℝ) < r := Nat.cast_pos.mpr hr'
    have hqp : (0:ℝ) < q := Nat.cast_pos.mpr hq'
    have hb : (scale r q:ℝ)^5*d^2 ≤ p*d.choose l := by
      apply le_of_mul_le_mul_right _ (show 0 < (q:ℝ)^(d-l) by positivity)
      rw [show p*d.choose l*(q:ℝ)^(d-l) = t from frac_split hl.le]
      exact_mod_cast budget_facet hr hq hl hd hm ht hk
    have hM : 0 < M := by unfold M repeatCost; positivity
    have hfrac : 2 ≤ (M:ℝ)*(err r*p) := by
      have hc : (0:ℝ) < d.choose l := Nat.cast_pos.mpr (Nat.choose_pos hl.le)
      have hx : (d.choose l:ℝ) ≤ 4*r*t := by exact_mod_cast hk.le
      rw [← frac_split hl.le (q := q) (t := t)] at hx
      apply le_of_mul_le_mul_right _ hc
      unfold M repeatCost m err p
      push_cast; field_simp; apply le_of_mul_le_mul_right _ hc; linarith
    have hmd : 2*((d-l:ℕ):ℝ) ≤ err r*d := by
      rw [err,div_mul_eq_mul_div,one_mul,le_div_iff₀ hrp]
      have h' : 2*(d-l)*r ≤ d :=
        (le_of_eq (show 2*(d-l)*r = r*2*(d-l) by ring)).trans
          ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left r hq)).trans hm.le)
      exact_mod_cast h'
    obtain ⟨R,hR,hc⟩ := star_sets (Fin (colors r q d m)) (Fin n)
      hd' hl.le hp h he.le (by linarith) hmd hM hfrac
      (by rw [Fintype.card_fin]; exact le_rfl)
      (by rw [Fintype.card_fin]; exact risk_colors hr hq hd' (Nat.sub_le ..) hb)
    rw [Fintype.card_fin] at hc
    exact on_stars_cover hl.le R hR hc
  apply (full _ hu).mono le_rfl
  change 1 ≤ (1+4*err r)*p
  nlinarith [mul_le_mul_of_nonneg_left he' he.le]

end Palette
end Cube

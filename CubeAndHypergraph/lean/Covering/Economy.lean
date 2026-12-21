import Covering.Radii
import Covering.Offer
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Charge the rare sample and the exceptions against the main sample. -/
open Real
noncomputable section
namespace Cube.Focus

variable {r d q l e t R b c : ℕ} {N D C u : ℝ}

lemma offer_large (hc : 1 ≤ C) (hu : 0 < u) (he : d ≤ e) (t R : ℕ) :
    (d:ℝ)/2 ≤ offer d t R e C u := by
  have c0 : 0 < C := by linarith
  have h := entropy_nn d R e c0.le
  have hl : 1/2 ≤ log 2 := by linarith [log_two_gt_d9]
  calc
    _ = (d:ℝ)*(1/2)*1 := by ring
    _ ≤ entropy d R e C := by
      unfold entropy
      have : d ≤ R*d+e := by omega
      gcongr
    _ = u*(entropy d R e C/u) := by field_simp
    _ ≤ _ := by
      unfold offer
      gcongr
      · linarith
      · exact le_add_of_nonneg_left (by positivity)

lemma reserve_price (hr : 64 ≤ r) (hd : r^5 ≤ d) (hD : (d:ℝ)/2 ≤ D) :
    (1+(r:ℝ))*3 ≤ err r*D := by
  have rp : (0:ℝ) < r := Nat.cast_pos.mpr (by omega)
  have h : (1+r)*6*r ≤ d := by
    have h3 : r^3 ≤ d := (Nat.pow_le_pow_right (by omega : 0 < r) (by decide : 3 ≤ 5)).trans hd
    nlinarith [Nat.mul_le_mul_left (r*r) hr]
  rw [err,one_div,inv_mul_eq_div,le_div_iff₀ rp]
  apply le_trans _ hD
  have h' : (1+(r:ℝ))*6*r ≤ d := by exact_mod_cast h
  linarith

lemma second_price (hr : 64 ≤ r) (hd : r^5 ≤ d) :
    (1+(r:ℝ))*(2*r*(d+1:ℝ)^2)*(1/2^length r d) ≤ err r := by
  have rp : (0:ℝ) < r := Nat.cast_pos.mpr (by omega)
  have e : (1+(r:ℝ))*2*(r:ℝ)^2*(d+1:ℝ)^2 ≤ 2^length r d := by
    exact_mod_cast backup_bits hr hd
  unfold err
  field_simp
  linarith

lemma economy (hr : 64 ≤ r) (hd : r^5 ≤ d)
    (hbc : c-b ≤ 2*radius r d) (hN : 0 < N) (hn : N ≤ 2^e)
    (hD : (d:ℝ)/2 ≤ D) :
    N * cost d (length r d) b c (length r d) e (firstRate r D N) (secondRate r d D N)
      ≤ (1+20*err r)*D := by
  have h0 : 0 ≤ D := le_trans (by positivity) hD
  have ep := err_pos hr
  have eu := err_low hr
  have m : (1+4*err r)*(1+10*err r) ≤ 1+18*err r := by
    nlinarith [mul_le_mul_of_nonneg_right eu ep.le]
  have p : N/2^e ≤ 1 := (div_le_one (by positivity)).mpr hn
  have rp : (0:ℝ) < r := Nat.cast_pos.mpr (by omega)
  calc
    _ ≤ N*((1+4*err r)*firstRate r D N + (1+(r:ℝ))*extra (secondRate r d D N)
          (length r d) e) := by
      have f : 0 ≤ firstRate r D N := by unfold firstRate; positivity
      have g : 0 ≤ extra (secondRate r d D N) (length r d) e := by
        unfold extra secondRate; positivity
      unfold cost
      gcongr
      · exact shift_loss hr hd b c hbc
      · exact shift_large hr d
    _ = (1+4*err r)*(1+10*err r)*D +
        (1+(r:ℝ))*(2*r*(d+1:ℝ)^2)*(1/2^length r d)*D +
        (1+(r:ℝ))*3*(N/2^e) := by
      unfold firstRate extra secondRate
      field_simp
      ring
    _ ≤ (1+18*err r)*D + err r*D + err r*D*1 := by
      have hp := reserve_price hr hd hD
      have hs := second_price hr hd
      gcongr
    _ = _ := by ring

end Cube.Focus

import EvenKhintchine.SliceRpow

noncomputable section
namespace EK.Slice
open Real
variable {q k : ℝ}

def majorSlope (q k : ℝ) := k^q/k*(1+(1-q)/k)/2
def minorSlope (q k : ℝ) := k^q/k^4*(1+k/(2*(3-q)))
def debit (q k : ℝ) := k^q/k^4*((1-q)*k^2-5*farCoeff q)
def margin (q L H k : ℝ) := 16/5*k^q*L+debit q k*H

theorem buffer_split (q k : ℝ) :
    buffer q k = majorSlope q k-5*farCoeff q*minorSlope q k := by
  unfold buffer majorSlope minorSlope
  ring

set_option maxHeartbeats 1000000 in
theorem scaled_pade (hq : 0 < q) (hu : q ≤ 1) (hk : 3 ≤ k) :
    pade q (k/(k+2))*((1-(1-q)/k)/k) ≤ (1+(1-q)/(k+2))/(k+2) := by
  have h0 : 0 < k := by linarith
  have hd := denom_pos hq.le hu (by positivity : 0 ≤ k/(k+2))
  have h1 : 0 ≤ 2-q := by linarith
  have h2 : 0 ≤ 3-q := by linarith
  have h3 := sub_nonneg.mpr hu
  have he : ( (1+(1-q)/(k+2))/(k+2) - pade q (k/(k+2))*((1-(1-q)/k)/k) ) *
      (k^2*(k+2)^3*denom q (k/(k+2))) =
      4*(2-q)*(1-q)*(k*(3-q)+2*(1-q)) := by
    unfold pade
    field_simp
    unfold denom
    field_simp
    ring
  apply sub_nonneg.mp
  exact nonneg_of_mul_nonneg_left (le_trans (by positivity) he.ge) (by positivity)

theorem major_step (hq : 0 < q) (hu : q ≤ 1) (hk : 3 ≤ k) :
    majorSlope q k-majorSlope q (k+2) ≤ (1-q)*k^q/k^2 := by
  have h0 : 0 < k := by linarith
  have hn : 0 ≤ (1-(1-q)/k)/k := by
    apply div_nonneg _ h0.le
    rw [sub_nonneg,div_le_iff₀ h0];linarith
  have hp := mul_le_mul_of_nonneg_left (le_trans
    (mul_le_mul_of_nonneg_right (pade_upper hq hu (by positivity : 0 ≤ k/(k+2))) hn)
    (scaled_pade hq hu hk)) (show 0 ≤ (k+2)^q by positivity)
  rw [div_rpow h0.le (by positivity),← mul_assoc,mul_div_cancel₀ _ (by positivity)] at hp
  unfold majorSlope
  linear_combination hp/2

theorem slope_power {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {v : ℝ} (hv : v ≤ 0) :
    b^v*(1-v*((b-a)/b)) ≤ a^v := by
  have he : 1-(b-a)/b=a/b := by field_simp;ring
  have h := neg_tangent (t:=(b-a)/b) hv (by rw [he];positivity)
  rw [he,div_rpow ha.le hb.le,le_div_iff₀ (by positivity)] at h
  rwa [mul_comm]

theorem minor_step (hu : q ≤ 1) (hk : 3 ≤ k) :
    k^q/k^4 ≤ minorSlope q k-minorSlope q (k+2) := by
  have h0 : 0 < k := by linarith
  have hd : 0 < 3-q := by linarith
  have hh := slope_power h0 (by positivity : 0 < k+2) (by linarith : q-3 ≤ 0)
  rw [rpow_sub (by positivity),rpow_sub h0,rpow_ofNat,rpow_ofNat] at hh
  unfold minorSlope
  field_simp at hh ⊢
  linarith only [mul_le_mul_of_nonneg_left hh h0.le,hh]

theorem buffer_step (hq : 0 < q) (hu : q ≤ 1) (hk : 3 ≤ k) :
    buffer q k-buffer q (k+2) ≤ debit q k := by
  have h0 : 0 < k := by linarith
  have ha : 0 ≤ farCoeff q := by unfold farCoeff;linarith
  have he : debit q k = (1-q)*k^q/k^2-5*farCoeff q*(k^q/k^4) := by
    unfold debit
    field_simp
  rw [buffer_split,buffer_split,he]
  linarith only [major_step hq hu hk,mul_le_mul_of_nonneg_left (minor_step hu hk) ha]

theorem buffer_cap (hu : q ≤ 1) (hk : 3 ≤ k) :
    2*(k+1)*buffer q (k+2) ≤ (k+1)^q := by
  have hk' : 0 < k := by linarith
  have hd : 0 < 3-q := by linarith
  have ha : 0 ≤ farCoeff q := by unfold farCoeff;linarith
  have hh := slope_power (by positivity : 0 < k+1) (by positivity : 0 < k+2)
    (by linarith : q-1 ≤ 0)
  rw [rpow_sub_one (by positivity),rpow_sub_one (by positivity)] at hh
  have ht : 2*(k+1)*majorSlope q (k+2) ≤ (k+1)^q := by
    unfold majorSlope
    field_simp at hh ⊢
    linarith only [hh]
  rw [buffer_split]
  have hn : 0 ≤ 2*(k+1)*5*farCoeff q*minorSlope q (k+2) := by
    unfold minorSlope;positivity
  linarith only [ht,hn]

end EK.Slice

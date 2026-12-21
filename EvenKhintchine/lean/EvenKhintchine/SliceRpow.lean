import EvenKhintchine.SliceBounds

noncomputable section
namespace EK.Slice
open Real
variable {q k : ℝ}

theorem top_upper (hq : 0 < q) (hu : q ≤ 1) {r : ℝ} (hr : 0 ≤ r) :
    r^q * denom q r ≤ top q r := by
  have hd := denom_pos hq.le hu hr
  apply le_trans (mul_le_mul_of_nonneg_right (pade_upper hq hu hr) hd.le)
  rw [pade,sub_mul,div_mul_cancel₀ _ hd.ne']
  exact le_rfl

theorem top_inverse (hq : 0 < q) (hu : q ≤ 1) {r : ℝ} (hr : 0 < r) :
    denom q (1/r) ≤ r^q * top q (1/r) := by
  have h := mul_le_mul_of_nonneg_left
    (top_upper hq hu (by positivity : 0 ≤ 1/r)) (by positivity : 0 ≤ r^q)
  rw [← mul_assoc,← mul_rpow hr.le (by positivity),mul_one_div,div_self hr.ne',one_rpow,one_mul] at h
  exact h

theorem top_pos (hq : 0 < q) (hu : q ≤ 1) {r : ℝ} (hr : 0 < r) :
    0 < top q r :=
  (mul_pos (rpow_pos_of_pos hr q) (denom_pos hq.le hu hr.le)).trans_le (top_upper hq hu hr.le)

theorem rpow_three (hq : 0 < q) (hu : q ≤ 1) (hk : 3 ≤ k) :
    1+q ≤ k^q ∧ 7/8+8/5*q ≤ k^q := by
  have h := (top_inverse hq hu (by norm_num : (0:ℝ) < 3)).trans
    (mul_le_mul_of_nonneg_right (rpow_le_rpow (by norm_num) hk hq.le)
      (top_pos hq hu (by norm_num)).le)
  have hp := top_pos hq hu (by norm_num : (0:ℝ) < 1/3)
  exact ⟨le_of_mul_le_mul_right ((sub_nonneg.mp (three_unit hq.le hu)).trans h) hp,
    le_of_mul_le_mul_right ((sub_nonneg.mp (three_line hq.le hu)).trans h) hp⟩

theorem rpow_five (hq : 0 < q) (hu : q ≤ 1) (hk : 5 ≤ k) :
    7/8+12/5*q ≤ k^q := by
  have h := top_inverse hq hu (by norm_num : (0:ℝ) < 2)
  have g := top_inverse hq hu (by norm_num : (0:ℝ) < 5/2)
  rw [show 1/(5/2:ℝ)=2/5 by norm_num] at g
  have h1 := top_pos hq hu (by norm_num : (0:ℝ)<1/2)
  have h2 := top_pos hq hu (by norm_num : (0:ℝ)<2/5)
  have hh := mul_le_mul h g (denom_pos hq.le hu (by norm_num)).le (by positivity)
  rw [mul_mul_mul_comm,← mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by norm_num),
    show 2*(5/2:ℝ)=5 by norm_num] at hh
  apply le_trans _ (rpow_le_rpow (by norm_num) hk hq.le)
  apply le_of_mul_le_mul_right _ (mul_pos h1 h2)
  linarith only [hh,five_line hq.le hu]

theorem rpow_high (hq : 0 ≤ q) (hu : q ≤ 1) (hk : 0 ≤ k) :
    k^q ≤ 1+(k-1)*q := by
  have h := geom_mean_le_arith_mean2_weighted hq (sub_nonneg.mpr hu) hk zero_le_one (by ring)
  rw [one_rpow,mul_one] at h
  linarith only [h]

def buffer (q k : ℝ) := k^q/k*((1+(1-q)/k)/2-
  5*farCoeff q*(1+k/(2*(3-q)))/k^3)

theorem buffer_three (hq : 0 < q) (hu : q ≤ 1) :
    rate q ≤ buffer q 3 ∧ buffer q 3 ≤ initialFee q/4 := by
  have h := top_inverse hq hu (by norm_num : (0:ℝ)<3)
  have hr : 0 < 3-q := by linarith
  have he : buffer q 3 = 3^q*cap q/(3*(3-q)) := by
    unfold buffer cap
    field_simp;ring
  have hc : 0 ≤ rate q := by unfold rate;positivity
  have ht := top_pos hq hu (by norm_num : (0:ℝ)<1/3)
  have h3 := denom_pos hq.le hu (by norm_num : (0:ℝ) ≤ 1/3)
  have h4 := denom_pos hq.le hu (by norm_num : (0:ℝ) ≤ 3)
  have h5 := sub_nonneg.mp (buffer_lower hq.le hu)
  have h6 : 0 ≤ cap q := nonneg_of_mul_nonneg_left (by
    exact le_trans (by positivity) h5) h3
  rw [he,le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  constructor
  · apply le_of_mul_le_mul_right _ ht
    linarith only [h5,mul_le_mul_of_nonneg_left h h6]
  · apply le_of_mul_le_mul_right _ h4
    linarith only [buffer_upper hq.le hu,
      mul_le_mul_of_nonneg_left (top_upper hq hu (by norm_num : (0:ℝ) ≤ 3)) h6]

end EK.Slice

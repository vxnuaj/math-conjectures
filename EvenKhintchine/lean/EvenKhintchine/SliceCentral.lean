import EvenKhintchine.SliceScale
import EvenKhintchine.SliceLeft
import EvenKhintchine.SlicePeak
import EvenKhintchine.SliceShift

noncomputable section
namespace EK.Slice
open Real Set

variable {q r t s y : ℝ}

private theorem obj_mul (f : ℝ → ℝ) (hy : 0 < y) (s : ℝ) :
    (s*y)^4*obj f y = s^4*weight y*f y := by
  unfold obj
  field_simp

theorem low_scale (l : Bool) (hq : 0 < q) (hu : q ≤ 1) (hr : 0 ≤ r)
    (hy : 0 < y) (h1 : 1+2*r ≤ y) (he : 1+2*r = s*y) :
    96*r^2*edge q r+weight (s*y)/4 ≤ s^4*weight y*lowerQ l y := by
  rw [← obj_mul _ hy,← he]
  have ht : 0 < 1+2*r := by positivity
  rcases le_total r 1 with h|h
  · have hh := lower_extend l (by linarith : 1 ≤ 1+2*r) h1 (by linarith)
    apply le_trans _ (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (1+2*r)^4))
    rw [obj,mul_div_cancel₀ _ (by positivity)]
    have hc := mul_le_mul_of_nonneg_left (edge_small l hq hu hr h) (sq_nonneg r)
    unfold lowerQ weight
    linarith only [hc]
  have hh := roof l (show 3 ≤ y by linarith)
  apply (edge_bound hq hu h).trans
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (hh.1.trans hh.2) (by positivity)

theorem high_scale (l : Bool) (hr : 0 ≤ r)
    (hy : 0 < y) (h1 : 1+2*r ≤ y) (he : 1+2*r = s*y) :
    96*r^2*(2*r/3) ≤ s^4*weight y*upperQ l y := by
  rw [← obj_mul _ hy,← he]
  have hh := upper_mono l (by linarith : 1 ≤ 1+2*r) h1
  apply le_trans _ (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (1+2*r)^4))
  rw [obj,mul_div_cancel₀ _ (by positivity)]
  have hc : 0 ≤ upperQ l (1+2*r)*(1+r)^2-4*r := by
    cases l
    · exact shortB_at _ hr
    · exact longB_at _ hr
  unfold weight
  linarith only [mul_nonneg (sq_nonneg r) hc]

theorem central_right (l : Bool) (hq : 0 < q) (hu : q ≤ 1) (hs : 0 < s)
    (hv : s ≤ 1) (ht : 1 ≤ s*y) :
    |1-s*y|^(q+2) ≤ (curve hq hs).herm y + factor q*s^4*weight y*poly l q y := by
  have hy : 0 < y := pos_of_mul_pos_right (zero_lt_one.trans_le ht) hs.le
  let r := (s*y-1)/2
  have hr : 0 ≤ r := by unfold r;linarith
  have he : 1+2*r=s*y := by unfold r;ring
  have h1 : 1+2*r ≤ y := he.le.trans (mul_le_of_le_one_left hy.le hv)
  have ha := edge_exact hq hr
  rw [he] at ha
  have hb := curve_shift hq hu hs hv ht
  have hc := mul_le_mul_of_nonneg_left (peak_le hq hu hr) (sq_nonneg r)
  have h := mix_mono hq.le hu (low_scale l hq hu hr hy h1 he) (high_scale l hr hy h1 he)
  unfold mix lowerQ upperQ at h
  unfold mix at hc
  have h' : 96*r^2*peak q r+(1-q)/4*weight (s*y) ≤
      s^4*weight y*(poly l q y+(1-q)/4) := by
    unfold poly mix
    linarith only [hc,h]
  linarith only [ha,hb,mul_le_mul_of_nonneg_left h' (factor_pos hq).le]

/-- The two majorants for the layer of sign sum one. -/
theorem central (l : Bool) (hq : 0 < q) (hu : q ≤ 1) (hs : 0 < s)
    (hv : s ≤ 1) (y : ℝ) :
    |1-s*y|^(q+2) ≤ (curve hq hs).herm y + factor q*s^4*weight y*poly l q y := by
  rcases le_total (s*y) 1 with ht|ht
  · exact central_left l hq hu hs hv ht
  · exact central_right l hq hu hs hv ht

end EK.Slice

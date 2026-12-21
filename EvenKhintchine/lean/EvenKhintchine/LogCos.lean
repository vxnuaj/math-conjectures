import EvenKhintchine.Pattern

noncomputable section
namespace EK.Transition
open Real Set
variable {M x y : ℝ}

theorem cos_half (hx : |x| ≤ 1) : 1/2 ≤ cos x := by
  have h := pow_le_pow_left₀ (abs_nonneg _) hx 2
  rw [sq_abs] at h
  linarith [one_sub_sq_div_two_le_cos (x:=x)]

private theorem secant (hx : |x| ≤ 1) :
    |-(1/cos x^2) + 1 + x^2| ≤ 8*x^4 := by
  have hc := cos_half hx
  have hc' : 1/4 ≤ cos x^2 := by nlinarith
  have hs : |sin x| ≤ |x| := abs_sin_le_abs
  have hs' : sin x^2 ≤ x^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hs 2
  have hg : |x| - |x|^3/6 ≤ |sin x| := by
    have h := (sin_ge_sub_cube (abs_nonneg x)).trans (le_abs_self _)
    rcases le_total 0 x with ha|ha
    · simpa only [abs_of_nonneg ha] using h
    · simpa only [abs_of_nonpos ha,sin_neg,abs_neg] using h
  have hl : x^2-sin x^2 ≤ x^4 := by
    have h1 := mul_le_mul_of_nonneg_right (show |x| - |sin x| ≤ |x|^3/6 by linarith)
      (show 0 ≤ |x| + |sin x| by positivity)
    have h2 := mul_le_mul_of_nonneg_left (show |x| + |sin x| ≤ 2*|x| by linarith)
      (show 0 ≤ |x|^3/6 by positivity)
    have h3 := h1.trans h2
    rw [mul_comm (|x| - _),← sq_sub_sq,sq_abs,sq_abs,show |x|^3/6 * (2*|x|) = (|x|^2)^2/3 by ring,sq_abs] at h3
    nlinarith [sq_nonneg (x^2)]
  apply le_of_mul_le_mul_right _ (show 0 < cos x^2 by linarith)
  have hn : cos x^2 ≠ 0 := by linarith
  have he : (-(1/cos x^2)+1+x^2)*cos x^2 = x^2-sin x^2-x^2*sin x^2 := by
    rw [add_mul,add_mul,neg_mul,div_mul_cancel₀ _ hn,show cos x ^ 2 = 1 - sin x ^ 2 by
      linarith [sin_sq_add_cos_sq x]]
    ring
  have hh := mul_le_mul_of_nonneg_left hc' (show 0 ≤ x^4 by positivity)
  have hz : |-(1/cos x^2) + 1 + x^2| * cos x^2 =
      |x^2-sin x^2-x^2*sin x^2| := by rw [← he,abs_mul,abs_of_pos (show 0 < cos x^2 by linarith)]
  rw [hz]
  exact abs_le.mpr ⟨by nlinarith [mul_le_mul_of_nonneg_left hs' (sq_nonneg x)],
    by nlinarith [mul_nonneg (sq_nonneg x) (sq_nonneg (sin x))]⟩

def logRem (x : ℝ) := log (cos x) + x^2/2 + x^4/12
def logSlope (x : ℝ) := -tan x + x + x^3/3

private theorem rem_deriv (hx : |x| ≤ 1) : HasDerivAt logRem (logSlope x) x := by
  have hc : cos x ≠ 0 := by linarith [cos_half hx]
  have h := hasDerivAt_id' x
  unfold logRem logSlope
  rw [tan_eq_sin_div_cos]
  convert! ((((hasDerivAt_cos x).log hc).add ((h.fun_pow 2).div_const 2)).add
    ((h.fun_pow 4).div_const 12)) using 1
  ring

private theorem slope_deriv (hx : |x| ≤ 1) :
    HasDerivAt logSlope (-(1/cos x^2) + 1 + x^2) x := by
  have hc : cos x ≠ 0 := by linarith [cos_half hx]
  have h := hasDerivAt_id' x
  unfold logSlope
  convert! (((hasDerivAt_tan hc).neg.add h).add ((h.fun_pow 3).div_const 3)) using 1
  ring

theorem slope_diff (hM : M ≤ 1) (hx : |x| ≤ M) (hy : |y| ≤ M) :
    |logSlope x - logSlope y| ≤ (8*M^4) * |x-y| := by
  simp only [← norm_eq_abs]
  apply Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s:=Icc (-M) M)
    (f' := fun x => -(1/cos x^2)+1+x^2) _ _ (convex_Icc ..)
    (abs_le.mp hy) (abs_le.mp hx)
  · exact fun z hz => (slope_deriv ((abs_le.mpr hz).trans hM)).hasDerivWithinAt
  intro z hz
  rw [norm_eq_abs]
  refine (secant ((abs_le.mpr hz).trans hM)).trans ?_
  have hh := pow_le_pow_left₀ (abs_nonneg z) (abs_le.mpr hz) 4
  rw [← abs_pow,abs_of_nonneg (show 0 ≤ z^4 by positivity)] at hh
  linarith

theorem slope_small (hM : M ≤ 1) (hx : |x| ≤ M) :
    |logSlope x| ≤ 8*M^4 * |x| := by
  have h0 : logSlope 0 = 0 := by simp [logSlope]
  simpa only [h0, sub_zero] using slope_diff hM hx
    (show |(0:ℝ)| ≤ M by rw [abs_zero]; exact (abs_nonneg x).trans hx)

theorem rem_second (hM : M ≤ 1) (hx : |x| ≤ M) (hy : |y| ≤ M) :
    |logRem x - logRem y - logSlope y*(x-y)| ≤ 8*M^4 * (x-y)^2 := by
  let s := Icc (-M) M ∩ Icc (y-|x-y|) (y+|x-y|)
  have hsy : y ∈ s := ⟨abs_le.mp hy,by constructor <;> linarith [abs_nonneg (x-y)]⟩
  have hsx : x ∈ s := ⟨abs_le.mp hx,by
    constructor <;> linarith [(abs_le.mp (le_refl |x-y|)).1,(abs_le.mp (le_refl |x-y|)).2]⟩
  have hd (z : ℝ) (hz : z ∈ s) :
      HasDerivWithinAt (fun z => logRem z - z * logSlope y) (logSlope z - logSlope y) s z := by
    simpa only [one_mul] using ((rem_deriv ((abs_le.mpr hz.1).trans hM)).fun_sub
      ((hasDerivAt_id' z).mul_const (logSlope y))).hasDerivWithinAt (s:=s)
  have hb (z : ℝ) (hz : z ∈ s) : ‖logSlope z - logSlope y‖ ≤ 8*M^4 * |x-y| := by
    rw [norm_eq_abs]
    exact (slope_diff hM (abs_le.mpr hz.1) hy).trans (mul_le_mul_of_nonneg_left
      (abs_le.mpr ⟨by linarith [hz.2.1],by linarith [hz.2.2]⟩) (by positivity))
  have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hb
    ((convex_Icc ..).inter (convex_Icc ..)) hsy hsx
  rw [norm_eq_abs,norm_eq_abs,mul_assoc (8*_ ),← sq,sq_abs] at hh
  convert! hh using 2
  ring

theorem rem_small (hM : M ≤ 1) (hx : |x| ≤ M) :
    |logRem x| ≤ 8*M^4 * x^2 := by
  have hh := rem_second hM hx
    (show |(0:ℝ)| ≤ M by rw [abs_zero]; exact (abs_nonneg x).trans hx)
  simpa [show logRem 0 = 0 by simp [logRem],show logSlope 0 = 0 by simp [logSlope]] using hh

theorem log_approx (hx : |x| ≤ 1) :
    |log (cos x) + x^2/2| ≤ 9*x^4 := by
  have hh := rem_small hx (le_refl _)
  rw [← abs_pow,abs_of_nonneg (show 0 ≤ x^4 by positivity)] at hh
  have h4 : x^4*x^2 ≤ x^4 := by
    have h := pow_le_pow_left₀ (abs_nonneg x) hx 2
    rw [sq_abs,one_pow] at h
    exact mul_le_of_le_one_right (by positivity) h
  unfold logRem at hh
  exact abs_le.mpr ⟨by linarith [(abs_le.mp hh).1,pow_nonneg (sq_nonneg x) 2],
    by linarith [(abs_le.mp hh).2,pow_nonneg (sq_nonneg x) 2]⟩

theorem log_gauss (hx : |x| ≤ 1) :
    log (cos x) ≤ -(x^2)/16 := by
  have hc : 0 < cos x := by linarith [cos_half hx]
  have hh := cos_gaussian_shift (v:=x) (by linarith [pi_gt_three]) 0
  simp only [add_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_div,
    abs_of_pos hc] at hh
  exact (log_le_iff_le_exp hc).mpr hh
end EK.Transition

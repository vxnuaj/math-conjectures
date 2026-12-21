import EvenKhintchine.ShiftCurvature

noncomputable section
namespace EK.Five
open Real Set
variable {a b p x : ℝ}

def major (p a b x : ℝ) :=
  a^p+linear p a b*x+quadratic p a b*x^2+cubic p a b*|x|^3

theorem major_one (p a b : ℝ) :
    a^p+linear p a b+quadratic p a b+cubic p a b = (a+b)^p := by
  unfold quadratic cubic
  ring

theorem major_aux (ha : 0 ≤ a) (hb : 0 < b) (hp : 2 < p) (hu : p < 3) (hx : 0 ≤ x) :
    (a+b*x)^p ≤ major p a b x := by
  rcases hx.eq_or_lt with rfl|h
  · simp [major]
  by_cases hx1 : x = 1
  · rw [hx1,major];simpa using (major_one p a b).symm.le
  by_contra! hh
  let l := ((a+b*x)^p-major p a b x)/(x^2*(x-1)^2)
  have hn : 0 < x^2*(x-1)^2 := mul_pos (sq_pos_of_pos h)
    (sq_pos_of_ne_zero (sub_ne_zero.mpr hx1))
  have hl : 0 < l := div_pos (sub_pos.mpr hh) hn
  have he : l*(x^2*(x-1)^2) = (a+b*x)^p-major p a b x := div_mul_cancel₀ _ hn.ne'
  obtain ⟨d0,d1,d2,h0,h1,h2,h3⟩ := shift_data ha hb hp l
  refine d0.no_extra d1 d2 (shift_mono ha hb hp hu hl) h0 h1 h2 h3 h hx1 ?_
  rw [major,abs_of_nonneg hx] at he
  unfold f0 shiftErr poly
  linarith only [he]

/-- Hermite comparison on the positive half-line, reflected across the constant term. -/
theorem shift_major (ha : 0 ≤ a) (hb : 0 < b) (hp : 2 < p) (hu : p < 3) (x : ℝ) :
    |a+b*x|^p ≤ major p a b x := by
  rcases le_or_gt 0 x with h|h
  · rw [abs_of_nonneg (by positivity : 0 ≤ a+b*x)]
    exact major_aux ha hb hp hu h
  have h1 := reflection ha hp (show 0 ≤ b*(-x) by
    exact mul_nonneg hb.le (neg_nonneg.mpr h.le))
  have h2 := major_aux ha hb hp hu (neg_pos.mpr h).le
  rw [show a-b*(-x)=a+b*x by ring] at h1
  rw [major,abs_neg,abs_of_neg h,linear] at h2
  rw [major,abs_of_neg h,linear]
  linarith only [h1,h2]

theorem cubic_at_least (ha : 0 ≤ a) (hb : 0 < b) (hab : 1 ≤ a+b) (hp : 2 < p) (hu : p < 3) :
    b^3*(p-2) ≤ 3*(a+b)*cubic p a b := by
  have h0 := sub_pos.mpr hp
  have h1 : 2 ≤ p*(p-1) := by nlinarith
  have h2 : 1 ≤ (a+b)^(p-2) := one_le_rpow hab h0.le
  rw [show p-2=p-3+1 by ring,rpow_add_one (by linarith : a+b ≠ 0)] at h2
  have h3 := mul_le_mul_of_nonneg_left (cubic_lower ha hb hp hu) (add_nonneg ha hb.le)
  have h4 := mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 zero_le_one (by linarith))
    (show 0 ≤ b^3*(p-2) by positivity)
  linarith only [h3,h4]

end EK.Five

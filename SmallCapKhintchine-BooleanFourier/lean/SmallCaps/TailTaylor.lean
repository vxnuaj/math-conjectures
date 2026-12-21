import SmallCaps.TailChallenge

noncomputable section
namespace SmallCaps.GV
open Real Finset MeasureTheory Filter Topology
variable {x y t v u α b : ℝ} {n : ℕ}
open SmallCaps.Tilt
open Complex (I)
variable {h : ℝ} {a : Vec n}

/-! A global oscillatory Taylor bound. Keeping the real part of the
exponential in the remainder avoids cutting off the Gaussian integral
at a parameter-dependent power of the spacing. -/

theorem cos_err (x : ℝ) : |cos x-1+x^2/2| ≤ x^4/24 := by
  have hm : cos x ≤ 1-x^2/2+x^4/24 := by
    rcases le_total 0 x with hx|hx
    · exact cos_upper hx
    simpa only [cos_neg, neg_sq,show (-x)^4 = x^4 by ring] using cos_upper (neg_nonneg.mpr hx)
  rw [abs_of_nonneg (by linarith only [one_sub_sq_div_two_le_cos (x := x)] : 0 ≤ cos x-1+x^2/2)]
  linarith only [hm]

theorem sin_err (x : ℝ) : |sin x - x| ≤ |x|^3/6 := by
  have h (y : ℝ) (hy : 0 ≤ y) : |sin y-y| ≤ y^3/6 := by
    rw [abs_of_nonpos (sub_nonpos.mpr (sin_le hy))]
    linarith only [sin_lower hy]
  rcases le_total 0 x with hx|hx
  · rw [abs_of_nonneg hx]; exact h x hx
  rw [abs_of_nonpos hx]
  simpa only [sin_neg,neg_sub_neg,abs_sub_comm] using h _ (neg_nonneg.mpr hx)

def quad (x y : ℝ) : ℂ := 1 + ↑x*I - ↑(x^2/2 : ℝ) + ↑y

theorem rot_cubic (x : ℝ) : ‖rot x-quad x 0‖ ≤ |x|^3 := by
  rcases le_total 1 |x| with hx|hx
  · rw [show rot x-quad x 0 = (rot x-1-↑x*I)+↑(x^2/2:ℝ) by simp only [quad,Complex.ofReal_zero]; ring]
    apply (norm_add_le _ _).trans
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ x^2/2)]
    linarith only [rot_remainder x,mul_le_mul_of_nonneg_right hx (sq_nonneg |x|),sq_abs x]
  have he : rot x-quad x 0 = ↑(cos x-1+x^2/2:ℝ)+↑(sin x-x:ℝ)*I := by
    apply Complex.ext <;> simp only [rot,quad,Complex.sub_re,Complex.sub_im,
      Complex.add_re,Complex.add_im,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,
      Complex.one_re,Complex.one_im,Complex.mul_I_re,Complex.mul_I_im,Complex.ofReal_re,
      Complex.ofReal_im] <;> ring
  rw [he]
  apply (norm_add_le _ _).trans
  rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
  linarith only [cos_err x,sin_err x,mul_le_mul_of_nonneg_left hx (show 0 ≤ |x|^3 by positivity),
    Even.pow_abs (show Even 4 by decide) x,show 0 ≤ |x|^3 by positivity]

theorem exp_error (y : ℝ) : |exp y-1-y| ≤ y^2 * exp (max 0 y) := by
  rw [abs_of_nonneg (by linarith only [add_one_le_exp y] : 0 ≤ exp y-1-y)]
  rcases le_total y 0 with h|h
  · rw [max_eq_left h,exp_zero]
    have he := exp_neg_upper (neg_nonneg.mpr h)
    rw [neg_neg] at he
    linarith only [he,sq_nonneg y]
  rw [max_eq_right h]
  have he : 1-y^2 ≤ (1+y)*exp (-y) := by
    linarith only [mul_le_mul_of_nonneg_left (add_one_le_exp (-y))
      (show 0 ≤ 1+y by positivity)]
  have he' := mul_le_mul_of_nonneg_right he (exp_pos y).le
  rw [mul_assoc (1+y),← exp_add,neg_add_cancel,exp_zero] at he'
  linarith only [he']

theorem rot_exp (x y : ℝ) :
    ‖rot x * ↑(exp y) - quad x y‖ ≤ (|x|^3 + |x| * |y| + y^2)*exp (max 0 y) := by
  have he : rot x * ↑(exp y) - quad x y = rot x-quad x 0 + (rot x-1)*↑y +
      rot x*↑(exp y-1-y:ℝ) := by unfold quad; push_cast; ring
  rw [he]
  apply (norm_add_le _ _).trans
  apply (add_le_add (norm_add_le _ _) (le_refl _)).trans
  rw [norm_mul,norm_mul,rot_norm,one_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
  have hm := add_le_add (rot_cubic x) (mul_le_mul_of_nonneg_right (rot_sub_one x) (abs_nonneg y))
  rw [add_mul]
  exact add_le_add (hm.trans (le_mul_of_one_le_right (by positivity)
    (one_le_exp_iff.mpr (le_max_left 0 y)))) (exp_error y)

end SmallCaps.GV


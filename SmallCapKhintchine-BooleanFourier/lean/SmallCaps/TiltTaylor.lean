import SmallCaps.TiltVariance

noncomputable section
namespace SmallCaps.Tilt
open Real Finset MeasureTheory
variable {n : ℕ} {a : Vec n} {t v x : ℝ}

open Complex (I)

/-! Remainders valid on the full real line. -/

def bell (v : ℝ) := exp (-(v^2/2))
def rot (v : ℝ) := Complex.exp (v*I)

theorem bell_pos (v : ℝ) : 0 < bell v := exp_pos _

theorem bell_le (v : ℝ) : bell v ≤ 1 := exp_le_one_iff.mpr (by nlinarith)

theorem bell_lower (v : ℝ) : 1 - v^2/2 ≤ bell v := by
  unfold bell
  linarith only [add_one_le_exp (-(v^2/2))]

theorem exp_neg_upper (hx : 0 ≤ x) : exp (-x) ≤ 1 - x + x^2/2 := by
  let f (y : ℝ) := 1 - y + y^2/2 - exp (-y)
  have h (y : ℝ) : HasDerivAt f (y-1+exp (-y)) y := by
    have hy := hasDerivAt_id' y
    convert ((hy.const_sub 1).fun_add ((hy.fun_pow 2).div_const 2)).fun_sub
      (hy.neg.exp) using 1 <;> try rfl
    norm_num
    ring
  apply sub_nonneg.mp (from_zero (f := f) h (by simp [f]) _ hx)
  intro y _
  linarith only [add_one_le_exp (-y)]

theorem sin_lower (hx : 0 ≤ x) : x-x^3/6 ≤ sin x := by
  let f (y : ℝ) := sin y-(y-y^3/6)
  have h (y : ℝ) : HasDerivAt f (cos y - (1-y^2/2)) y := by
    have hy := hasDerivAt_id' y
    convert (hasDerivAt_sin y).fun_sub (hy.fun_sub ((hy.fun_pow 3).div_const 6))
      using 1 <;> try rfl
    norm_num
    ring
  exact sub_nonneg.mp (from_zero (f := f) h (by simp [f])
    (fun y _ => sub_nonneg.mpr one_sub_sq_div_two_le_cos) hx)

theorem cos_upper (hx : 0 ≤ x) : cos x ≤ 1 - x^2/2 + x^4/24 := by
  let f (y : ℝ) := 1 - y^2/2 + y^4/24 - cos y
  have h (y : ℝ) : HasDerivAt f (sin y - (y-y^3/6)) y := by
    have hy := hasDerivAt_id' y
    convert ((((hy.fun_pow 2).div_const 2).const_sub 1).fun_add
      ((hy.fun_pow 4).div_const 24)).fun_sub (hasDerivAt_cos y) using 1 <;> try rfl
    norm_num
    ring
  exact sub_nonneg.mp (from_zero (f := f) h (by simp [f])
    (fun _ hy => sub_nonneg.mpr (sin_lower hy)) hx)

theorem sin_sq_lower (x : ℝ) : x^2 - x^4/3 ≤ sin x^2 := by
  have h (y : ℝ) (hy : 0 ≤ y) : y^2-y^4/3 ≤ sin y^2 := by
    linarith only [mul_le_mul_of_nonneg_left (sin_lower hy) hy,sq_nonneg (y-sin y)]
  rcases le_total 0 x with hx|hx
  · exact h x hx
  simpa only [sin_neg,neg_sq,Even.neg_pow (show Even 4 by decide)] using
    h (-x) (neg_nonneg.mpr hx)

theorem cos_bell (x : ℝ) : |cos x - bell x| ≤ x^4/8 := by
  have hh := cos_upper (abs_nonneg x)
  rw [cos_abs,sq_abs,Even.pow_abs (show Even 4 by decide)] at hh
  unfold bell
  rw [abs_le]
  constructor
  · linarith only [exp_neg_upper (show 0 ≤ x^2/2 by positivity),
      one_sub_sq_div_two_le_cos (x := x)]
  linarith only [hh,add_one_le_exp (-(x^2/2)),show 0 ≤ x^4 by positivity]

theorem sin_bell (x : ℝ) : |sin x - x * bell x| ≤ |x|^3/2 := by
  have h (y : ℝ) (hy : 0 ≤ y) : |sin y-y*bell y| ≤ y^3/2 := by
    rw [abs_le]
    constructor
    · linarith only [sin_lower hy,mul_le_mul_of_nonneg_left (bell_le y) hy,
        show 0 ≤ y^3 by positivity]
    linarith only [sin_le hy,mul_le_mul_of_nonneg_left (bell_lower y) hy]
  rcases le_total 0 x with hx|hx
  · rw [abs_of_nonneg hx]; exact h x hx
  rw [abs_of_nonpos hx]
  simpa only [sin_neg,show bell (-x) = bell x by simp [bell],neg_mul,neg_sub_neg,abs_sub_comm]
    using h (-x) (neg_nonneg.mpr hx)

theorem rot_norm (v : ℝ) : ‖rot v‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem rot_add (x y : ℝ) : rot (x+y) = rot x * rot y := by
  rw [rot,rot,rot,Complex.ofReal_add,add_mul,Complex.exp_add]

theorem rot_sub_one (v : ℝ) : ‖rot v - 1‖ ≤ |v| := by
  apply le_of_sq_le_sq _ (abs_nonneg _)
  rw [Complex.sq_norm,Complex.normSq_apply,sq_abs]
  simp only [rot,Complex.sub_re,Complex.sub_im,Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im,Complex.one_re,Complex.one_im]
  linarith only [sin_sq_add_cos_sq v,one_sub_sq_div_two_le_cos (x := v)]

theorem rot_remainder_aux (hx : 0 ≤ x) :
    2-2*cos x-2*x*sin x+x^2 ≤ x^4/4 := by
  let f (y : ℝ) := y^4/4-(2-2*cos y-2*y*sin y+y^2)
  have h (y : ℝ) : HasDerivAt f (2*y*(cos y-(1-y^2/2))) y := by
    have hy := hasDerivAt_id' y
    convert ((hy.fun_pow 4).div_const 4).fun_sub
      (((((hasDerivAt_cos y).const_mul 2).const_sub 2).fun_sub
        ((hy.const_mul 2).fun_mul (hasDerivAt_sin y))).fun_add (hy.fun_pow 2))
      using 1 <;> try rfl
    norm_num
    ring
  exact sub_nonneg.mp (from_zero (f := f) h (by simp [f])
    (fun _ hy => mul_nonneg (by positivity) (sub_nonneg.mpr one_sub_sq_div_two_le_cos)) hx)

theorem rot_remainder (v : ℝ) : ‖rot v - 1 - (v:ℂ)*I‖ ≤ v^2/2 := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp only [rot,Complex.sub_re,Complex.sub_im,Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im,Complex.one_re,Complex.one_im,Complex.mul_I_re,
    Complex.mul_I_im,Complex.ofReal_re,Complex.ofReal_im]
  have h : 2-2*cos v-2*v*sin v+v^2 ≤ v^4/4 := by
    rcases le_total 0 v with hv|hv
    · exact rot_remainder_aux hv
    have h := rot_remainder_aux (neg_nonneg.mpr hv)
    rw [cos_neg,sin_neg] at h
    linarith only [h]
  linarith only [h,sin_sq_add_cos_sq v]

end SmallCaps.Tilt


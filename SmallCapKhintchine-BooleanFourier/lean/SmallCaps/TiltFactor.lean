import SmallCaps.TiltTaylor

noncomputable section
namespace SmallCaps.Tilt
open Real Finset MeasureTheory
variable {n : ℕ} {a : Vec n} {t v x : ℝ}

open Complex (I)

/-! One tilted sign and its comparison with a shifted Gaussian. -/

def factor (x y : ℝ) : ℂ := (cos y : ℂ) + ↑(tanh x * sin y)*I
def baseFactor (x y : ℝ) : ℂ := rot (tanh x * y) * ↑(bell y)
def damping (x y : ℝ) := -(variance x * sin y^2 / 2)
def price (x y : ℝ) := 3/4*tanh x^2*y^2 + 3/8*y^4

theorem price_nonneg (x y : ℝ) : 0 ≤ price x y := by
  unfold price
  positivity

theorem factor_sq (x y : ℝ) :
    ‖factor x y‖^2 = 1 - variance x * sin y^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp only [factor,Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.mul_I_re,Complex.mul_I_im]
  unfold variance
  linarith only [sin_sq_add_cos_sq y]

theorem factor_bound (x y : ℝ) : ‖factor x y‖ ≤ exp (damping x y) := by
  apply le_of_sq_le_sq _ (exp_pos _).le
  rw [factor_sq,sq (exp _),← exp_add]
  unfold damping
  linarith only [add_one_le_exp (-(variance x*sin y^2/2) + -(variance x*sin y^2/2))]

theorem damping_nonpos (x y : ℝ) : damping x y ≤ 0 := by
  have hp := variance_pos x
  unfold damping
  exact neg_nonpos.mpr (by positivity)

theorem damping_lower (x y : ℝ) : -(y^2/2) ≤ damping x y := by
  have h := mul_le_mul (variance_le_one x) (sin_sq_le_sq (x := y))
    (sq_nonneg _) zero_le_one
  unfold damping
  linarith only [h]

theorem baseFactor_norm (x y : ℝ) : ‖baseFactor x y‖ = bell y := by
  rw [baseFactor,norm_mul,rot_norm,one_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (bell_pos _)]

theorem baseFactor_bound (x y : ℝ) : ‖baseFactor x y‖ ≤ exp (damping x y) := by
  rw [baseFactor_norm,bell]
  exact exp_le_exp.mpr (damping_lower x y)

theorem factor_diff (x y : ℝ) : ‖factor x y - baseFactor x y‖ ≤ price x y := by
  let b := tanh x
  have he : factor x y - baseFactor x y =
      (↑(cos y - bell y) : ℂ) + ↑(b*(sin y-y*bell y))*I -
      ↑(bell y)*(rot (b*y)-1-↑(b*y)*I) := by
    unfold b factor baseFactor
    push_cast
    ring
  have h₁ : ‖(↑(cos y - bell y) : ℂ)‖ ≤ y^4/8 := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact cos_bell y
  have h₂ : ‖(↑(b*(sin y-y*bell y)) : ℂ)*I‖ ≤ (b^2*y^2+y^4)/4 := by
    rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_mul]
    apply le_trans (mul_le_mul_of_nonneg_left (sin_bell y) (abs_nonneg b))
    have h := sq_nonneg (|b| * |y| - |y|^2)
    rw [show b^2=|b|^2 by rw [sq_abs],show y^2=|y|^2 by rw [sq_abs],
      show y^4=|y|^4 by rw [Even.pow_abs (show Even 4 by decide)]]
    linarith only [h]
  have h₃ : ‖(↑(bell y) : ℂ)*(rot (b*y)-1-↑(b*y)*I)‖ ≤ (b*y)^2/2 := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (bell_pos _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (bell_le y)).trans (rot_remainder _)
  rw [he]
  apply le_trans (norm_sub_le _ _)
  apply le_trans (add_le_add (le_trans (norm_add_le _ _) (add_le_add h₁ h₂)) h₃)
  unfold b price
  exact le_of_eq (by ring)

theorem factor_cosh (x y : ℝ) :
    Complex.cosh ((x:ℂ)+y*I) = ↑(cosh x) * factor x y := by
  have h : cosh x * tanh x = sinh x := by
    rw [tanh_eq_sinh_div_cosh,mul_div_cancel₀ _ (cosh_pos x).ne']
  rw [Complex.cosh_add,Complex.cosh_mul_I,Complex.sinh_mul_I,factor,
    ← Complex.ofReal_cos,← Complex.ofReal_sin,← Complex.ofReal_cosh,← Complex.ofReal_sinh,← h]
  push_cast
  ring

end SmallCaps.Tilt


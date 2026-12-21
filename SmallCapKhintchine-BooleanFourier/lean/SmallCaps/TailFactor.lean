import SmallCaps.TailTaylor

noncomputable section
namespace SmallCaps.GV
open Real Finset MeasureTheory Filter Topology
variable {x y t v u α b : ℝ} {n : ℕ}
open SmallCaps.Tilt
open Complex (I)
variable {h : ℝ} {a : Vec n}

def wave (x y : ℝ) := rot (tanh x*y) * (exp (-(variance x*y^2/2)) : ℂ)

def squareWave (x y : ℝ) := quad (tanh x*y) (-(variance x*y^2/2))

theorem wave_bound (x y : ℝ) : ‖wave x y‖ ≤ exp (damping x y) := by
  rw [wave,norm_mul,rot_norm,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (exp_pos _)]
  apply exp_le_exp.mpr
  unfold damping
  linarith only [mul_le_mul_of_nonneg_left (sin_sq_le_sq (x := y)) (variance_pos x).le]

theorem factor_squareWave (x y : ℝ) :
    ‖factor x y - squareWave x y‖ ≤ y^4/24+|tanh x| * |y|^3/6 := by
  rw [show factor x y - squareWave x y =
    ↑(cos y-1+y^2/2 : ℝ) + ↑(tanh x*(sin y-y) : ℝ)*I by
      unfold factor squareWave quad variance
      push_cast
      ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs,abs_mul,mul_div_assoc]
  exact add_le_add (cos_err _) (mul_le_mul_of_nonneg_left (sin_err _) (abs_nonneg _))

theorem wave_squareWave (x y : ℝ) :
    ‖wave x y - squareWave x y‖ ≤ 3/2*|tanh x| * |y|^3 + y^4/4 := by
  have hs : 0 ≤ variance x*y^2/2 := div_nonneg (mul_nonneg (variance_pos x).le (sq_nonneg y))
    (by norm_num)
  apply (rot_exp (tanh x*y) (-(variance x*y^2/2))).trans
  rw [max_eq_left (neg_nonpos.mpr hs),exp_zero,mul_one,abs_mul,abs_neg,abs_of_nonneg hs,neg_sq,mul_pow]
  have hb : |tanh x|^3 ≤ |tanh x| := by
    rw [pow_succ,sq_abs]
    exact mul_le_of_le_one_left (abs_nonneg _) (tanh_sq_lt_one _).le
  have hc : variance x*y^2/2 ≤ |y|^2/2 := by
    rw [sq_abs]
    linarith only [mul_le_mul_of_nonneg_right (variance_le_one x) (sq_nonneg y)]
  linarith only [mul_le_mul_of_nonneg_right hb (show 0 ≤ |y|^3 by positivity),
    mul_le_mul_of_nonneg_left hc (show 0 ≤ |tanh x| * |y| by positivity),
    pow_le_pow_left₀ hs hc 2,Even.pow_abs (show Even 4 by decide) y]

theorem factor_wave (x y : ℝ) :
    ‖factor x y - wave x y‖ ≤ 2*(|x| * |y|^3+y^4) := by
  have hm := dist_triangle (factor x y) (squareWave x y) (wave x y)
  simp only [dist_eq_norm] at hm
  rw [norm_sub_rev (squareWave x y)] at hm
  have hx : |tanh x| ≤ |x| := by
    rw [← sq_le_sq₀ (abs_nonneg _) (abs_nonneg _),sq_abs,sq_abs]
    exact tanh_le_square x
  linarith only [hm,wave_squareWave x y,factor_squareWave x y,
    mul_le_mul_of_nonneg_right hx (show 0 ≤ |y|^3 by positivity),
    show 0 ≤ |x| * |y|^3 by positivity,show 0 ≤ y^4 by positivity]

theorem coord_wave (ht : 0 < t) (hv : 0 ≤ v) (x : ℝ) :
    ‖factor (t*x) (x*v) - wave (t*x) (x*v)‖ ≤ 2*(t*v^3+v^4)*x^4 := by
  apply (factor_wave _ _).trans_eq
  rw [abs_mul,abs_mul,abs_of_pos ht,abs_of_nonneg hv,mul_pow,mul_pow]
  linear_combination (2*t*v^3)*Even.pow_abs (show Even 4 by decide) x

theorem wave_product (ha : normSq a = 1) (ht : 0 < t) (v : ℝ) :
    rot (-(t*v)) * (∏ i, wave (t*a i) (a i*v)) =
      rot (-(drift a t * v / t)) * ↑(exp (lost a t*v^2/2)) * ↑(bell v) := by
  have he (x y : ℝ) : wave x y = baseFactor x y * ↑(exp (tanh x^2*y^2/2)) := by
    rw [wave,baseFactor,mul_assoc,← Complex.ofReal_mul,bell,← exp_add,
      show -(variance x*y^2/2) = -(y^2/2)+tanh x^2*y^2/2 by unfold variance; ring]
  have hs : ∑ i, tanh (t*a i)^2*(a i*v)^2/2 = lost a t*v^2/2 := by
    rw [lost,sum_mul,sum_div]
    apply sum_congr rfl
    intro i _
    ring
  simp_rw [he]
  rw [prod_mul_distrib,← Complex.ofReal_prod,← exp_sum,hs,← mul_assoc,shifted_base ha ht]
  ring

end SmallCaps.GV


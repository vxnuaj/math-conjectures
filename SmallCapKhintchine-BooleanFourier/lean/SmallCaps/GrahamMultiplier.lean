import SmallCaps.GrahamModes
import SmallCaps.TiltTaylor

noncomputable section
namespace SmallCaps.GV
open Real Finset MeasureTheory Filter Topology
variable {x y t v u α b : ℝ} {n : ℕ}

open SmallCaps.Tilt
open Complex (I)

/-! Positive-frequency multiplier in angular units. It is 2π times
U_α(v/π) in the paper. -/

def ratio (α v : ℝ) := (exp (-α) : ℂ) * rot (-2*v)
def mult (α v : ℝ) : ℂ :=
  ↑(2*(π-v))*(1-ratio α v)⁻¹ +
  (α:ℂ)*I*((1-ratio α v)⁻¹-(1-(exp (-α):ℂ))⁻¹)

theorem ratio_norm (α v : ℝ) : ‖ratio α v‖ = exp (-α) := by
  rw [ratio,norm_mul,rot_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (exp_pos _)]

theorem ratio_lt (h : 0 < α) (v : ℝ) : ‖ratio α v‖ < 1 := by
  rw [ratio_norm]
  exact sub_pos.mp (one_exp_pos h)

theorem ratio_ne (h : 0 < α) (v : ℝ) : 1 - ratio α v ≠ 0 := by
  intro he
  have hh := ratio_lt h v
  rw [← sub_eq_zero.mp he,norm_one] at hh
  exact (lt_irrefl _ hh)

theorem mult_cont (h : 0 < α) : Continuous (mult α) := by
  have hc : Continuous (fun v => (1-ratio α v)⁻¹) := by
    apply Continuous.inv₀ _ (ratio_ne h)
    unfold ratio rot
    fun_prop
  unfold mult
  fun_prop

theorem rot_pow (u : ℝ) (j : ℕ) : rot u ^ j = rot (u*j) := by
  induction j with
  | zero => simp [rot]
  | succ j ih => rw [Nat.cast_succ,pow_succ,ih,mul_add,mul_one,rot_add]

theorem ratio_pow (α y v : ℝ) (j : ℕ) :
    ratio α v ^ j * rot (2*y*v) = (exp (-α*j):ℂ) * rot (2*(y-j)*v) := by
  rw [ratio,mul_pow,mul_assoc,rot_pow,← rot_add,← Complex.ofReal_pow,
    ← exp_nat_mul,mul_comm (j:ℝ),show -2*v*j+2*y*v=2*(y-j)*v by ring]

theorem mode_eq (α y v : ℝ) (j : ℕ) :
    ((↑(2*(π-v)) * ratio α v ^ j +
      (α:ℂ)*I*(ratio α v ^ j-(exp (-α):ℂ)^j))*rot (2*y*v)).re = mode α y j v := by
  rw [add_mul,mul_assoc,mul_assoc ((α:ℂ)*I),sub_mul,ratio_pow,← Complex.ofReal_pow,
    ← exp_nat_mul,mul_comm (j:ℝ)]
  simp only [rot,Complex.add_re,Complex.mul_re,Complex.sub_im,Complex.sub_re,
    Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,Complex.I_re,Complex.I_im,
    Complex.exp_ofReal_mul_I_im,Complex.exp_ofReal_mul_I_re]
  unfold mode
  ring

theorem mode_limit (h : 0 < α) (y v : ℝ) :
    Tendsto (fun n => ∑ j ∈ range n, mode α y j v) atTop
      (𝓝 ((mult α v * rot (2*y*v)).re)) := by
  have h₁ := hasSum_geometric_of_norm_lt_one (ratio_lt h v)
  have h₂ := hasSum_geometric_of_norm_lt_one
    (show ‖(exp (-α) : ℂ)‖ < 1 by
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (exp_pos _)]
      exact sub_pos.mp (one_exp_pos h))
  have h₃ := ((h₁.mul_left (↑(2*(π-v)) : ℂ)).add
    ((h₁.sub h₂).mul_left ((α:ℂ)*I))).mul_right (rot (2*y*v))
  have h₄ := (Complex.continuous_re.tendsto _).comp h₃.tendsto_sum_nat
  simpa only [Function.comp_def,Pi.add_apply,Pi.sub_apply,Complex.re_sum,
    mode_eq,mult] using h₄

theorem mode_bound (h : 0 < α) (y : ℝ) (hv : v ∈ Set.uIoc (0:ℝ) π) (j : ℕ) :
    |mode α y j v| ≤ exp (-α*j)*(2*π+α*2) := by
  rw [Set.uIoc_of_le pi_pos.le] at hv
  have h₁ : |2*((π-v)*cos (2*(y-j)*v))| ≤ 2*π := by
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),abs_of_nonneg (sub_nonneg.mpr hv.2)]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact (mul_le_of_le_one_right (sub_nonneg.mpr hv.2) (abs_cos_le_one _)).trans
      (sub_le_self _ hv.1.le)
  have h₂ : |α*(sin (2*(y-j)*v)-sin (2*y*v))| ≤ α*2 := by
    rw [abs_mul,abs_of_pos h]
    apply mul_le_mul_of_nonneg_left _ h.le
    exact (abs_sub _ _).trans (by linarith only [abs_sin_le_one (2*(y-j)*v),abs_sin_le_one (2*y*v)])
  rw [mode,abs_mul,abs_of_pos (exp_pos _)]
  exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add h₁ h₂)) (exp_pos _).le

theorem sum_bound (h : 0 < α) (y : ℝ) (hv : v ∈ Set.uIoc (0:ℝ) π) (n : ℕ) :
    ‖∑ j ∈ range n, mode α y j v‖ ≤ bern α/α * (2*π+α*2) := by
  rw [Real.norm_eq_abs]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (s := range n) (fun j _ => mode_bound h y hv j)).trans
  rw [← sum_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [le_div_iff₀ h,mul_comm,geom n h]
  exact mul_le_of_le_one_right (by linarith only [bern_one h]) (sub_le_self _ (exp_pos _).le)

def major (α y : ℝ) := ∫ v in (0:ℝ)..π, (mult α v * rot (2*y*v)).re

theorem integral_limit (h : 0 < α) (y : ℝ) :
    Tendsto (levelSum α y) atTop (𝓝 (major α y)) := by
  have hm (j : ℕ) : Continuous (mode α y j) := by unfold mode; fun_prop
  have hc (n : ℕ) : Continuous (fun v => ∑ j ∈ range n, mode α y j v) :=
    continuous_finsetSum _ fun _ _ => hm _
  have h₁ := intervalIntegral.tendsto_integral_filter_of_dominated_convergence (μ := volume)
    (fun _ => bern α/α * (2*π+α*2))
    (Eventually.of_forall (fun n => (hc n).aestronglyMeasurable))
    (Eventually.of_forall (fun n => Eventually.of_forall (fun _ hv => sum_bound h y hv n)))
    intervalIntegrable_const (Eventually.of_forall (fun v _ => mode_limit h y v))
  apply h₁.congr'
  exact Eventually.of_forall fun _ => intervalIntegral.integral_finsetSum
    (fun j _ => (hm j).intervalIntegrable _ _)

theorem graham_vaaler (h : 0 < α) (y : ℝ) :
    π^2 * target α y ≤ major α y ∧ (numerator y = 0 → π^2 * target α y = major α y) :=
  majorant h (integral_limit h y)

end SmallCaps.GV


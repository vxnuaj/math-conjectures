import SmallCaps.TailDenom

noncomputable section
namespace SmallCaps.GV
open Real Finset MeasureTheory Filter Topology
variable {x y t v u α b : ℝ} {n : ℕ}
open SmallCaps.Tilt
open Complex (I)
variable {h : ℝ} {a : Vec n}

def jump (α u : ℝ) : ℂ := ray α (2*u)/sep α u - (α:ℂ)/sep α 0

theorem jump_num (α u : ℝ) :
    ray α (2*u)*sep α 0 - (α:ℂ)*sep α u =
      ↑(2*u : ℝ)*I*↑(1-exp (-α)-α*exp (-α) : ℝ) +
      ↑(α*exp (-α) : ℝ)*(rot (-2*u)-1-↑(-2*u : ℝ)*I) := by
  rw [sep_zero,sep,ratio,ray]
  push_cast
  ring

theorem jump_real (hα : 0 < α) : |1-exp (-α)-α*exp (-α)| ≤ α^2 := by
  have hm : 0 ≤ 1-exp (-α)-α*exp (-α) := by
    have he : exp α * exp (-α) = 1 := by rw [← exp_add,add_neg_cancel,exp_zero]
    linarith only [he,mul_le_mul_of_nonneg_right (add_one_le_exp α) (exp_pos (-α)).le]
  rw [abs_of_nonneg hm]
  linarith only [add_one_le_exp (-α),mul_le_mul_of_nonneg_left (add_one_le_exp (-α)) hα.le]

theorem jump_num_le (hα : 0 < α) (u : ℝ) :
    ‖ray α (2*u)*sep α 0 - (α:ℂ)*sep α u‖ ≤ 2*α*|u| *(α+2*|u|) := by
  rw [jump_num]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ) < 2),Complex.norm_real,Real.norm_eq_abs,
    norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < α*exp (-α))]
  have he := mul_le_of_le_one_right hα.le (exp_le_one_iff.mpr (neg_nonpos.mpr hα.le))
  have hh := mul_le_mul he (rot_remainder (-2*u)) (norm_nonneg _) hα.le
  linarith only [mul_le_mul_of_nonneg_left (jump_real hα) (show 0 ≤ 2*|u| by positivity),
    hh,mul_nonneg hα.le (sq_nonneg u),congrArg (fun x : ℝ => α*x) (sq_abs u)]

theorem jump_bound (hα : 0 < α) (hα' : α ≤ 1) (hu : |u| ≤ π - 1/100) :
    ‖jump α u‖ ≤ 6408 * |u| := by
  rw [jump,div_sub_div _ _ (sep_ne hα u) (sep_ne hα 0),norm_div,norm_mul,
    div_le_iff₀ (mul_pos (norm_pos_iff.mpr (sep_ne hα u)) (norm_pos_iff.mpr (sep_ne hα 0)))]
  rw [mul_comm (sep α u) (α:ℂ)]
  apply (jump_num_le hα u).trans
  have hi := mul_le_mul (sep_linear hα hα' 0) (sep_ray hα hα' hu) (by positivity) (by positivity)
  linarith only [mul_le_mul_of_nonneg_right hi (abs_nonneg u)]

theorem mult_mid (α u : ℝ) :
    mult α u = (↑(2*π:ℝ):ℂ)/sep α u + I*jump α u := by
  rw [mult,jump,sep_zero,sep,ray]
  push_cast
  simp only [div_eq_mul_inv]
  linear_combination -((2:ℂ)*u*(1-ratio α u)⁻¹) * Complex.I_sq

theorem mult_edge (α u : ℝ) : mult α u = I * jump α (u-π) := by
  rw [mult,jump,sep_flip,sep_zero,sep,ray]
  push_cast
  simp only [div_eq_mul_inv]
  linear_combination -(2*(u-π)*(1-ratio α u)⁻¹) * Complex.I_sq

theorem band_edge (H : Band a t h) (hv : 1/100 ≤ h*v) (hu : h*v ≤ π) :
    ‖bandWeight t h v‖ ≤ 6408 * t*h^2*(π/h-v) := by
  have ht := H.tpos
  have hh := H.pos
  have ha : |h*v-π| ≤ π-1/100 := by rw [abs_of_nonpos (sub_nonpos.mpr hu)]; linarith only [hv]
  have hm := jump_bound (by positivity : 0 < 2*t*h) (by linarith only [H.th]) ha
  rw [abs_of_nonpos (sub_nonpos.mpr hu)] at hm
  rw [bandWeight,mult_edge,norm_mul,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (by positivity : 0 < t*h/π)]
  apply (mul_le_mul (div_le_self (by positivity : 0 ≤ t*h) (by linarith only [pi_gt_three] : 1 ≤ π))
    hm (norm_nonneg _) (by positivity)).trans
  exact le_of_eq (by field_simp; ring)

end SmallCaps.GV


import SmallCaps.TailDecay

noncomputable section
namespace SmallCaps.GV
open Real Finset MeasureTheory Filter Topology
variable {x y t v u α b : ℝ} {n : ℕ}
open SmallCaps.Tilt
open Complex (I)
variable {h : ℝ} {a : Vec n}

def sep (α u : ℝ) := 1 - ratio α u

theorem sep_real (α u : ℝ) : 1-exp (-α) ≤ ‖sep α u‖ := by
  simpa only [norm_one,ratio_norm,sep] using norm_sub_norm_le (1:ℂ) (ratio α u)

theorem sep_linear (hα : 0 < α) (hα' : α ≤ 1) (u : ℝ) :
    α ≤ 2 * ‖sep α u‖ := by
  linarith only [sep_real α u,exp_neg_upper hα.le,mul_le_mul_of_nonneg_right hα' hα.le]

theorem sub_rot (u : ℝ) : ‖1 - rot (-2*u)‖ = 2 * |sin u| := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp only [rot,Complex.sub_re,Complex.sub_im,Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im,Complex.one_re,Complex.one_im,mul_pow,sq_abs]
  rw [neg_mul,cos_neg,sin_neg]
  linarith only [sin_sq_add_cos_sq (2*u),cos_two_mul u,sin_sq_add_cos_sq u]

theorem sep_sin (hα : 0 < α) (u : ℝ) : |sin u| ≤ ‖sep α u‖ := by
  have he : ‖ratio α u-rot (-2*u)‖ = 1-exp (-α) := by
    rw [norm_sub_rev,ratio,← one_sub_mul,← Complex.ofReal_one,← Complex.ofReal_sub,
      norm_mul,rot_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (one_exp_pos hα)]
  have hm := dist_triangle (1:ℂ) (ratio α u) (rot (-2*u))
  simp only [dist_eq_norm,sub_rot,he] at hm
  unfold sep
  linarith only [hm,show 1-exp (-α) ≤ ‖1-ratio α u‖ from sep_real α u]

theorem abs_sine_edge (hu : |u| ≤ π - 1/100) : |u| ≤ 800 * |sin u| := by
  rcases le_total |u| (π/2) with h|h
  · have he : |u| ≤ 2*|sin u| := by
      apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
      rw [mul_pow,sq_abs,sq_abs]
      linarith only [sine_near h]
    linarith only [he,abs_nonneg (sin u)]
  have hy := mul_le_sin (show 0 ≤ π-|u| by linarith only [hu])
    (show π-|u| ≤ π/2 by linarith only [h])
  rw [sin_pi_sub,div_mul_eq_mul_div,div_le_iff₀ pi_pos] at hy
  have hs : sin |u| ≤ |sin u| := by
    rcases le_total 0 u with hc|hc
    · rw [abs_of_nonneg hc]; exact le_abs_self _
    rw [abs_of_nonpos hc,sin_neg]; exact neg_le_abs _
  linarith only [hy,hu,mul_le_mul_of_nonneg_left hs pi_pos.le,pi_lt_four,
    mul_le_mul_of_nonneg_right pi_lt_four.le (abs_nonneg (sin u))]

theorem sep_ray (hα : 0 < α) (hα' : α ≤ 1) (hu : |u| ≤ π - 1/100) :
    α + 2*|u| ≤ 1602 * ‖sep α u‖ := by
  linarith only [sep_linear hα hα' u,sep_sin hα u,abs_sine_edge hu]

theorem sep_ne (hα : 0 < α) (u : ℝ) : sep α u ≠ 0 := ratio_ne hα u

theorem sep_zero (α : ℝ) : sep α 0 = ↑(1-exp (-α) : ℝ) := by
  simp [sep,ratio,rot]

theorem sep_flip (α u : ℝ) : sep α (u-π) = sep α u := by
  have he : rot (2*π) = 1 := by
    unfold rot
    push_cast
    exact Complex.exp_two_pi_mul_I
  rw [sep,ratio,show -2*(u-π) = -2*u+2*π by ring,rot_add,he,mul_one]
  rfl

theorem sep_exp (α u : ℝ) : sep α u = 1-Complex.exp (-ray α (2*u)) := by
  unfold sep ratio ray rot
  rw [Complex.ofReal_exp,← Complex.exp_add]
  push_cast
  ring_nf

end SmallCaps.GV


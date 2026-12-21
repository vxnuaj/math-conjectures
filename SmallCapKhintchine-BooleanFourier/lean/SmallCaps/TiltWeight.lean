import SmallCaps.TiltProduct

noncomputable section
namespace SmallCaps.Tilt
open Real Finset MeasureTheory
variable {n : ℕ} {a : Vec n} {t v x : ℝ}

open Complex (I)

def ray (t v : ℝ) : ℂ := (t:ℂ) + v*I
def weight (t v : ℝ) : ℂ := ((t:ℂ) / ray t v)^2

theorem ray_re (t v : ℝ) : (ray t v).re = t := by simp [ray]
theorem ray_im (t v : ℝ) : (ray t v).im = v := by simp [ray]
theorem ray_ne (ht : 0 < t) (v : ℝ) : ray t v ≠ 0 := by
  intro h
  have hh := ray_re t v
  rw [h,Complex.zero_re] at hh
  exact ht.ne hh

theorem ray_norm (t v : ℝ) : ‖ray t v‖^2 = t^2+v^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply,ray_re,ray_im,sq,sq]

theorem ray_norm_ge (t v : ℝ) : t ≤ ‖ray t v‖ :=
  (ray_re t v).ge.trans (Complex.re_le_norm _)

theorem weight_norm (t v : ℝ) : ‖weight t v‖ = t^2/(t^2+v^2) := by
  rw [weight,norm_pow,norm_div,div_pow,ray_norm,Complex.norm_real,Real.norm_eq_abs,sq_abs]

theorem weight_le (ht : 0 < t) (v : ℝ) : ‖weight t v‖ ≤ 1 := by
  rw [weight_norm]
  exact (div_le_one (by positivity)).mpr (le_add_of_nonneg_right (sq_nonneg _))

theorem weight_bound (ht : 0 < t) (v : ℝ) : ‖weight t v‖ * v^2 ≤ t^2 := by
  rw [weight_norm,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [show 0 ≤ t^4 by positivity]

theorem weight_re (ht : 0 < t) (v : ℝ) :
    1-3*v^2/t^2 ≤ (weight t v).re := by
  unfold weight
  rw [sq ((t:ℂ) / ray t v),Complex.mul_re,Complex.div_re,Complex.div_im,ray_re,ray_im,Complex.ofReal_re,
    Complex.ofReal_im,Complex.normSq_eq_norm_sq,ray_norm]
  field_simp
  rw [← sub_nonneg]
  ring_nf
  positivity

theorem weight_diff (ht : 0 < t) (v : ℝ) :
    ‖weight t v - 1‖ ≤ 2*|v|/t := by
  let z : ℂ := t / ray t v
  have hr := ray_norm_ge t v
  have h₁ : ‖z‖ ≤ 1 := by
    rw [show z = _ from rfl,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht]
    exact (div_le_one (ht.trans_le hr)).mpr hr
  have h₂ : ‖z-1‖ ≤ |v|/t := by
    have he : z-1 = -(v*I)/ray t v := by
      rw [show z = _ from rfl,div_sub_one (ray_ne ht v)]
      simp only [ray,sub_add_cancel_left]
    rw [he,norm_div,norm_neg,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
    exact div_le_div_of_nonneg_left (abs_nonneg _) ht hr
  have h₃ : ‖z+1‖ ≤ 2 := by linarith [norm_add_le z 1,norm_one (α := ℂ)]
  change ‖z^2-1‖ ≤ _
  rw [show z^2-1 = (z+1)*(z-1) by ring,norm_mul,mul_div_assoc]
  exact mul_le_mul h₃ h₂ (norm_nonneg _) (by norm_num)

theorem rot_weight (ht : 0 < t) (v x : ℝ) :
    (weight t v * (rot x - 1)).re ≤ 2*|v|/t * |x| := by
  have h₀ : (rot x - 1).re ≤ 0 := by
    rw [Complex.sub_re,Complex.one_re]
    exact sub_nonpos.mpr ((Complex.re_le_norm _).trans_eq (rot_norm x))
  have he : weight t v * (rot x - 1) =
      (weight t v - 1)*(rot x - 1)+(rot x-1) := by ring
  rw [he,Complex.add_re]
  apply (add_le_of_nonpos_right h₀).trans
  apply (Complex.re_le_norm _).trans
  rw [norm_mul]
  exact mul_le_mul (weight_diff ht v) (rot_sub_one x) (norm_nonneg _) (by positivity)

def contrast (a : Vec n) (t v : ℝ) :=
  (weight t v * psi a t v).re - (weight t v).re * bell v

def centralCost (a : Vec n) (t v : ℝ) :=
  (3/4*lost a t*v^2+3/8*fourth a*v^4)*exp (-(3/10)*v^2) +
    8*deficit a t/t^2 * (v^2 * bell v)

theorem contrast_central (ha : normSq a = 1) (ht : 10 ≤ t) (hr : lost a t ≤ 1/3)
    (hv : lost a t*v^2 ≤ t^2/6) : contrast a t v ≤ centralCost a t v := by
  have ht₀ : 0 < t := by linarith only [ht]
  let x := -(drift a t * v / t)
  have h₁ : (weight t v * (psi a t v - rot x * ↑(bell v))).re ≤
      (3/4*lost a t*v^2+3/8*fourth a*v^4)*exp (-(3/10)*v^2) := by
    apply (Complex.re_le_norm _).trans
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (weight_le ht₀ v)).trans
      (central_product ha ht hr hv)
  have h₂ := rot_weight ht₀ v x
  unfold x at h₂
  rw [abs_neg,abs_div,abs_of_pos ht₀,abs_mul,abs_of_nonneg (drift_nonneg _ _)] at h₂
  have h₃ : 2*|v|/t * (drift a t*|v|/t) ≤ 8*deficit a t/t^2 * v^2 := by
    rw [div_mul_div_comm,← sq]
    rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    rw [show 2*|v| * (drift a t*|v|) = 2*drift a t*|v|^2 by ring,sq_abs]
    linarith only [mul_le_mul_of_nonneg_right (drift_upper a t) (sq_nonneg v)]
  have h₄ := mul_le_mul_of_nonneg_right (h₂.trans h₃) (bell_pos v).le
  change (weight t v * (rot x - 1)).re * bell v ≤ _ at h₄
  rw [mul_sub,mul_one,Complex.sub_re] at h₄
  rw [mul_sub,← mul_assoc,Complex.sub_re,Complex.mul_re (weight t v * rot x),Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,sub_zero] at h₁
  unfold centralCost contrast
  linarith only [h₁,h₄]

end SmallCaps.Tilt


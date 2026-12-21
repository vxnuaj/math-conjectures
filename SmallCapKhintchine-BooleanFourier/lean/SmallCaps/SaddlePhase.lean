import SmallCaps.SaddleScalar

noncomputable section
namespace SmallCaps.Tilt
open Real Finset MeasureTheory
variable {n : ℕ} {a : Vec n} {t v x b r z : ℝ}

open Complex (I)

/-! The phase is cubic after matching the tilt to the shifted kernel. -/

theorem sin_cos_cubic (x : ℝ) : |sin x - x*cos x| ≤ |x|^3/3 := by
  suffices ∀ y : ℝ, 0 ≤ y → |sin y - y*cos y| ≤ |y|^3/3 by
    rcases le_total 0 x with h|h
    · exact this _ h
    simpa only [sin_neg,cos_neg,neg_mul,show -sin x - -(x*cos x) = -(sin x - x*cos x) by ring,abs_neg] using
      this _ (neg_nonneg.mpr h)
  intro y hy
  have h (u : ℝ) : HasDerivAt (fun v => sin v - v * cos v) (u*sin u) u := by
    convert (hasDerivAt_sin u).fun_sub ((hasDerivAt_id' u).fun_mul
      (hasDerivAt_cos u)) using 1 <;> try rfl
    ring
  have h' (u : ℝ) : HasDerivAt (fun v : ℝ => v^3/3) (u^2) u := by
    convert ((hasDerivAt_id' u).fun_pow 3).div_const 3 using 1 <;> try rfl
    norm_num
  have h₀ (u : ℝ) (hu : 0 ≤ u) : |u*sin u| ≤ u^2 := by
    rw [abs_mul,abs_of_nonneg hu,sq]
    exact mul_le_mul_of_nonneg_left (abs_sin_le_abs.trans_eq (abs_of_nonneg hu)) hu
  have hp := from_zero (fun u => (h' u).fun_sub (h u)) (by simp)
    (fun u hu => sub_nonneg.mpr (abs_le.mp (h₀ u hu)).2) hy
  have hn := from_zero (fun u => (h' u).fun_add (h u)) (by simp)
    (fun u hu => by linarith only [(abs_le.mp (h₀ u hu)).1]) hy
  rw [abs_of_nonneg hy]
  exact abs_le.mpr ⟨by linarith only [hn],sub_nonneg.mp hp⟩

def rootWeight (t v : ℝ) : ℂ := rot (v/t) * t / ray t v
def adjusted (t v : ℝ) : ℂ := weight t v * rot (2*v/t)

theorem adjusted_sq (t v : ℝ) : adjusted t v = rootWeight t v ^ 2 := by
  rw [adjusted,rootWeight,weight,show 2*v/t = v/t+v/t by ring,rot_add]
  ring

theorem adjusted_norm (t v : ℝ) : ‖adjusted t v‖ = ‖weight t v‖ := by
  rw [adjusted,norm_mul,rot_norm,mul_one]

theorem root_im (ht : 0 < t) (v : ℝ) : |(rootWeight t v).im| ≤ |v|^3/(3*t^3) := by
  have he : (rootWeight t v).im = ‖weight t v‖ * (sin (v/t) - v/t * cos (v/t)) := by
    rw [rootWeight,Complex.div_im,Complex.mul_im,Complex.mul_re,rot,
      Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,ray_re,ray_im,
      Complex.ofReal_re,Complex.ofReal_im,Complex.normSq_eq_norm_sq,ray_norm,weight_norm]
    field_simp
    ring
  rw [he,abs_mul,abs_of_nonneg (norm_nonneg _)]
  apply (mul_le_of_le_one_left (abs_nonneg _) (weight_le ht _)).trans
  apply (sin_cos_cubic (v/t)).trans
  rw [abs_div,abs_of_pos ht,div_pow]
  exact le_of_eq (by ring)

theorem adjusted_gap (ht : 0 < t) (v : ℝ) :
    ‖weight t v‖ - (adjusted t v).re ≤ 2*v^6/(9*t^6) := by
  rw [← adjusted_norm,adjusted_sq,norm_pow,Complex.sq_norm,Complex.normSq_apply,
    sq (rootWeight _ _),Complex.mul_re]
  have h := pow_le_pow_left₀ (abs_nonneg _) (root_im ht v) 2
  rw [sq_abs,div_pow,mul_pow,← pow_mul,← pow_mul] at h
  norm_num at h
  rw [show |v|^6 = v^6 by rw [show (6:ℕ) = 2*3 by decide,pow_mul,sq_abs,pow_mul],
    le_div_iff₀ (by positivity)] at h
  rw [le_div_iff₀ (by positivity)]
  linarith only [h]

theorem norm_real_diff (z : ℂ) :
    ‖z - (‖z‖ : ℂ)‖^2 = 2*‖z‖*(‖z‖-z.re) := by
  rw [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,
    Complex.ofReal_im]
  have h := Complex.sq_norm z
  rw [Complex.normSq_apply] at h
  linarith only [h]

theorem adjusted_diff (ht : 0 < t) (v : ℝ) :
    ‖adjusted t v - (‖weight t v‖ : ℂ)‖ ≤ 2*|v|^3/(3*t^3) := by
  apply le_of_sq_le_sq _ (by positivity)
  have h := norm_real_diff (adjusted t v)
  rw [adjusted_norm] at h
  rw [h]
  apply (mul_le_mul_of_nonneg_left (adjusted_gap ht v) (by positivity : 0 ≤ 2*‖weight t v‖)).trans
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (weight_le ht v)
    (by norm_num : (0:ℝ) ≤ 2)) (by positivity : 0 ≤ 2*v^6/(9*t^6))).trans
  rw [div_pow,mul_pow,mul_pow,← pow_mul,← pow_mul,
    show |v|^(3*2) = v^(3*2) by rw [pow_mul,← pow_mul, Nat.mul_comm 3 2,pow_mul,sq_abs,pow_mul]]
  exact le_of_eq (by ring)

end SmallCaps.Tilt

import SmallCaps.MovingShift

noncomputable section
namespace SmallCaps.Tilt
open Real Finset MeasureTheory
variable {n : ℕ} {a : Vec n} {t v x b r z : ℝ}


theorem rot_weight_lb (ht : 0 < t) (v x : ℝ) :
    -(2*|v|/t * |x| + x^2/2) ≤ (weight t v * (rot x - 1)).re := by
  have h : |((weight t v - 1)*(rot x - 1)).re| ≤ 2*|v|/t * |x| := by
    apply (Complex.abs_re_le_norm _).trans
    rw [norm_mul]
    exact mul_le_mul (weight_diff ht v) (rot_sub_one x) (norm_nonneg _) (by positivity)
  have h' := (Complex.abs_re_le_norm _).trans (rot_remainder x)
  rw [Complex.sub_re,Complex.mul_re,Complex.I_re,Complex.ofReal_im,mul_zero,zero_mul,sub_zero,sub_zero] at h'
  rw [show weight t v * (rot x - 1) =
      (weight t v - 1)*(rot x - 1)+(rot x-1) by ring,Complex.add_re]
  linarith only [(abs_le.mp h).1,(abs_le.mp h').1]

def penalty (t x : ℝ) := 2*|x|/t^2
def fullPenalty (t x : ℝ) := penalty t x + x^2/(2*t^2)

theorem center_phase (a : Vec n) (ht : 0 < t) (v z : ℝ) :
    let p := (moved t z v * center a t v).re - (weight t v).re * bell v;
    -(fullPenalty t (z-drift a t))*(v^2 * bell v) ≤ p ∧
    p ≤ penalty t (z-drift a t)*(v^2 * bell v) := by
  let d := z-drift a t
  have he : (moved t z v * center a t v).re - (weight t v).re * bell v =
      (weight t v * (rot (d*v/t) - 1)).re * bell v := by
    rw [moved,center,← mul_assoc,mul_assoc (weight t v),← rot_add,
      show z*v/t + -(drift a t*v/t) = d*v/t by unfold d; ring,mul_sub,mul_one,
      Complex.sub_re,Complex.mul_re (weight t v * rot _),Complex.ofReal_re,
      Complex.ofReal_im,mul_zero,sub_zero,sub_mul _ _ (bell v)]
  have he' : 2*|v|/t * |d*v/t| = penalty t d * v^2 := by
    rw [abs_div,abs_of_pos ht,abs_mul,div_mul_div_comm,← sq,
      show 2*|v| *(|d| *|v|) = 2*|d| *|v|^2 by ring,sq_abs,penalty,div_mul_eq_mul_div]
  have hl := rot_weight_lb ht v (d*v/t)
  have hu := rot_weight ht v (d*v/t)
  rw [he'] at hl hu
  have hn : -(penalty t d*v^2+(d*v/t)^2/2) = -(fullPenalty t d)*v^2 := by
    rw [fullPenalty,div_pow,mul_pow]
    ring
  rw [hn] at hl
  dsimp only
  rw [he,← mul_assoc,← mul_assoc (penalty t _)]
  exact ⟨mul_le_mul_of_nonneg_right hl (bell_pos v).le,mul_le_mul_of_nonneg_right hu (bell_pos v).le⟩

def differential (a : Vec n) (t z v : ℝ) :=
  (moved t z v * psi a t v).re - (weight t v).re * bell v

theorem differential_bound (a : Vec n) (ht : 0 < t) (z v : ℝ) :
    -(fullPenalty t (z-drift a t))*(v^2 * bell v)-normError a t v ≤ differential a t z v ∧
    differential a t z v ≤ penalty t (z-drift a t)*(v^2 * bell v)+normError a t v := by
  have h := Complex.abs_re_le_norm (moved t z v * (psi a t v-center a t v))
  rw [norm_mul,moved_norm,mul_sub,Complex.sub_re,← normError] at h
  obtain ⟨hl,hu⟩ := center_phase a ht v z
  unfold differential
  constructor <;> linarith only [(abs_le.mp h).1,(abs_le.mp h).2,hl,hu]

theorem moved_bounds (ha : normSq a = 1) (ht : 4 ≤ t)
    (hr : lost a t ≤ 1/3) (z : ℝ) :
    normalIntegral t - (13*lost a t + fullPenalty t (z-drift a t))*mass0 ≤
      movedIntegral a t z ∧
    movedIntegral a t z ≤ normalIntegral t + (13*lost a t + penalty t (z-drift a t))*mass0 := by
  have ht' : 0 < t := by linarith only [ht]
  have h₁ : Integrable (fun v => (moved t z v * psi a t v).re) := (moved_int ht' a z).re
  have hi : Integrable (differential a t z) := h₁.sub (normal_re_integrable ht')
  have he : (∫ v, differential a t z v) = movedIntegral a t z - normalIntegral t :=
    integral_sub h₁ (normal_re_integrable ht')
  have hc := normError_int ht' a
  have hu := integral_mono hi ((bell_sq_integrable.const_mul _).add hc)
    (fun v => (differential_bound a ht' z v).2)
  have hl := integral_mono ((bell_sq_integrable.const_mul _).sub hc) hi
    (fun v => (differential_bound a ht' z v).1)
  simp only [Pi.add_apply,Pi.sub_apply,integral_add (bell_sq_integrable.const_mul _) hc,
    integral_sub (bell_sq_integrable.const_mul _) hc,integral_const_mul,bell_sq_integral,he] at hu hl
  constructor <;> linarith only [hl,hu,centered_L1 ha ht hr]

theorem normal_lb (ht : 4 ≤ t) : 4/5*mass0 ≤ normalIntegral t := by
  apply le_trans _ (normalIntegral_lower (by linarith only [ht]))
  apply mul_le_mul_of_nonneg_right _ mass0_pos.le
  have h : 3/t^2 ≤ 3/16 := div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    (by nlinarith only [ht])
  linarith only [h]

theorem normalCall_pos (ht : 4 ≤ t) : 0 < normalCall t := by
  have ht' : 0 < t := by linarith only [ht]
  have h := (mul_pos (by norm_num : (0:ℝ)<4/5) mass0_pos).trans_le (normal_lb ht)
  rw [normal_identity ht'] at h
  exact pos_of_mul_pos_right h (scale_pos ht').le

end SmallCaps.Tilt


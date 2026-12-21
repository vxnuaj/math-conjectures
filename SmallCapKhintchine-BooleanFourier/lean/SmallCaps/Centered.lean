import SmallCaps.SaddleStop

noncomputable section
namespace SmallCaps.Tilt
open Real Finset MeasureTheory
variable {n : ℕ} {a : Vec n} {t v x b r z : ℝ}


/-! Weighted L¹ approximation before applying any additional phase. -/

theorem lost_le_fourth (a : Vec n) (t : ℝ) : lost a t ≤ t^2 * fourth a := by
  rw [lost,fourth,mul_sum]
  apply sum_le_sum
  intro i _
  exact (mul_le_mul_of_nonneg_left (tanh_le_square (t*a i)) (sq_nonneg _)).trans_eq (by ring)

theorem power_scale (a : Vec n) (t : ℝ) (i : Fin n) :
    t^2 * power a t i ≤ 1 := (power_bound a t i).trans (tanh_sq_lt_one _).le

theorem fourth_scale (a : Vec n) (t : ℝ) :
    t^4 * fourth a ≤ (t^2 * lost a t + 2) * (t^2 * lost a t) := by
  have h : t^4 * fourth a ≤ (t^2 * lost a t + 1) * (t^2 * lost a t) +
      t^4 * weightedFourth a t := by
    generalize hy : t^2 * lost a t + 1 = u
    rw [fourth,lost,weightedFourth,mul_sum,mul_sum,mul_sum,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro i _
    have h' : a i^2 * tanh (t*a i)^2 ≤ lost a t :=
      single_le_sum (f := fun j => a j^2 * tanh (t*a j)^2)
        (fun _ _ => by positivity) (mem_univ i)
    have hp := power_scale a t i
    unfold power variance at hp ⊢
    have hi : t^2*a i^2 ≤ t^2 * lost a t+1 := by
      linarith only [hp,mul_le_mul_of_nonneg_left h' (sq_nonneg t)]
    rw [← hy]
    linarith only [mul_le_mul_of_nonneg_right hi
      (show 0 ≤ t^2*a i^2*tanh (t*a i)^2 by positivity)]
  linarith only [h,mul_le_mul_of_nonneg_left (weightedFourth_le a t) (sq_nonneg t)]

theorem fourth_min (a : Vec n) (t : ℝ) :
    min 1 (t^4 * fourth a) ≤ 3 * (t^2 * lost a t) := by
  rcases le_total 1 (t^2*lost a t) with h|h
  · linarith only [h,min_le_left (1:ℝ) (t^4*fourth a)]
  apply (min_le_right _ _).trans
  exact (fourth_scale a t).trans (mul_le_mul_of_nonneg_right (by linarith only [h])
    (mul_nonneg (sq_nonneg t) (lost_nonneg a t)))

theorem quarter_fourth (ht : 4 ≤ t) (hr : lost a t ≤ 1/3) :
    fourth a ≤ 1/2*lost a t := by
  have hb : 16 ≤ t^2 := by nlinarith only [ht]
  have he : t^2 * lost a t + 2 ≤ t^2/2 := by
    linarith only [hb,mul_le_mul_of_nonneg_left hr (sq_nonneg t)]
  apply le_of_mul_le_mul_left _ (pow_pos (show 0 < t by linarith) 4)
  linarith only [fourth_scale a t,mul_le_mul_of_nonneg_right he
    (mul_nonneg (sq_nonneg t) (lost_nonneg a t))]

theorem quarter_decay (ha : normSq a = 1) (hr : lost a t ≤ 1/3)
    (ht : 4 ≤ t) (hv : lost a t*v^2 ≤ t^2/6) :
    decay a t v + v^2/32 ≤ -(1/4)*v^2 := by
  have h := decay_le a t v
  rw [retained_eq ha] at h
  have hq : weightedFourth a t * v^2 ≤ 1/6 := by
    apply le_of_mul_le_mul_left _ (show 0 < t^2 by nlinarith only [ht])
    linarith only [hv,mul_le_mul_of_nonneg_right (weightedFourth_le a t) (sq_nonneg v)]
  linarith only [h,mul_le_mul_of_nonneg_right hq (sq_nonneg v),
    mul_le_mul_of_nonneg_right hr (sq_nonneg v),sq_nonneg v]

theorem quarter_damping (a : Vec n) (ht : 4 ≤ t) (v : ℝ) (i : Fin n) :
    -(v^2/32) ≤ damping (t*a i) (a i*v) := by
  have h := mul_le_mul_of_nonneg_left (sin_sq_le_sq (x := a i*v)) (variance_pos (t*a i)).le
  have hf : power a t i ≤ 1/16 := by
    linarith only [power_scale a t i,mul_le_mul_of_nonneg_right
      (show 16 ≤ t^2 by nlinarith only [ht]) (power_nonneg a t i)]
  unfold power at hf
  unfold damping
  linarith only [h,mul_le_mul_of_nonneg_right hf (sq_nonneg v)]

def smoothError (v : ℝ) := 3/4 * gm 2 (1/4) v + 3/16 * gm 4 (1/4) v

theorem smoothError_int : Integrable smoothError :=
  ((gm_integrable (by norm_num : (0:ℝ) < 1/4) 2).const_mul _).add
    ((gm_integrable (by norm_num : (0:ℝ) < 1/4) 4).const_mul _)

theorem smoothError_nonneg (v : ℝ) : 0 ≤ smoothError v := by
  unfold smoothError gm; positivity

theorem smoothError_integral : (∫ v, smoothError v) ≤ 45/8 * mass0 := by
  have h : (0:ℝ) < 1/4 := by norm_num
  have h₀ : (∫ x, gm 0 (1/4) x) ≤ 3/2 * mass0 := by
    rw [gm_zero]
    have := mass0_pos
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_sqrt (by positivity),mul_pow,mass0_sq]
    linarith only [pi_pos]
  have h₂ := gm_recur h 0
  have h₄ := gm_recur h 2
  norm_num at h₂ h₄
  unfold smoothError
  rw [integral_add ((gm_integrable h 2).const_mul _)
    ((gm_integrable h 4).const_mul _),integral_const_mul,integral_const_mul]
  linarith only [h₀,h₂,h₄]

def center (a : Vec n) (t v : ℝ) := rot (-(drift a t * v / t)) * ↑(bell v)
def normError (a : Vec n) (t v : ℝ) := ‖weight t v‖ * ‖psi a t v - center a t v‖

theorem center_norm (a : Vec n) (t v : ℝ) : ‖center a t v‖ = bell v := by
  rw [center,norm_mul,rot_norm,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (bell_pos _)]

theorem normError_central (ha : normSq a = 1) (ht : 4 ≤ t)
    (hr : lost a t ≤ 1/3) (hv : lost a t*v^2 ≤ t^2/6) :
    normError a t v ≤ lost a t * smoothError v := by
  have ht' : 0 < t := by linarith only [ht]
  apply (mul_le_of_le_one_left (norm_nonneg _) (weight_le ht' v)).trans
  rw [center,← shifted_base ha ht',psi,← mul_sub,norm_mul,rot_norm,one_mul]
  have h := prod_diff (f := fun i => factor (t*a i) (a i*v))
    (g := fun i => baseFactor (t*a i) (a i*v))
    (p := fun i => price (t*a i) (a i*v)) (fun _ => factor_bound _ _)
    (fun _ => baseFactor_bound _ _) (fun _ => factor_diff _ _) (quarter_damping a ht v) univ
  rw [price_sum] at h
  apply h.trans
  apply (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (quarter_decay ha hr ht hv))
    (by rw [← price_sum]; exact sum_nonneg (fun _ _ => price_nonneg _ _))).trans
  unfold smoothError gm
  linarith only [mul_le_mul_of_nonneg_right (quarter_fourth ht hr)
    (show 0 ≤ v^4*exp (-(1/4)*v^2) by positivity)]

end SmallCaps.Tilt


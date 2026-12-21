import SmallCaps.SaddleBudget

noncomputable section
namespace SmallCaps.Tilt
open Real Finset MeasureTheory
variable {n : ℕ} {a : Vec n} {t v x b r z : ℝ}

/-! The phase estimate only uses product differences at small variance loss. -/

theorem drift_control (x : ℝ) :
    loss x ≤ x*(x-tanh x) ∧ x*(x-tanh x) ≤ x^2*tanh x^2 := by
  suffices ∀ z : ℝ, 0 ≤ z → loss z ≤ z*(z-tanh z) ∧ z*(z-tanh z) ≤ z^2*tanh z^2 by
    rcases le_total 0 x with h|h
    · exact this _ h
    simpa only [tanh_neg,loss,cosh_neg,neg_sq,show -x - -tanh x = -(x-tanh x) by ring,
      neg_mul_neg] using this (-x) (neg_nonneg.mpr h)
  intro z hz
  constructor
  · let F := fun y => y*(y-tanh y)-loss y
    have h (y : ℝ) : HasDerivAt F (y*tanh y^2) y := by
      have h₁ := hasDerivAt_id' y
      convert (h₁.fun_mul (h₁.fun_sub (tanh_deriv y))).fun_sub
        (loss_deriv y) using 1 <;> try rfl
      unfold variance
      ring
    exact sub_nonneg.mp (from_zero (f := F) h (by simp [loss,F])
      (fun _ hy => mul_nonneg hy (sq_nonneg _)) hz)
  have h := variance_tanh hz
  unfold variance at h
  linarith only [mul_le_mul_of_nonneg_left h hz]

theorem deficit_le_drift (a : Vec n) (t : ℝ) : deficit a t ≤ drift a t :=
  sum_le_sum fun _ _ => (drift_control _).1

theorem drift_le_lost (a : Vec n) (t : ℝ) : drift a t ≤ t^2 * lost a t := by
  rw [lost,mul_sum]
  apply sum_le_sum
  intro i _
  rw [← mul_assoc,← mul_pow]
  exact (drift_control _).2

theorem power_under (a : Vec n) (ht : 24/5 ≤ t) (i : Fin n) :
    power a t i ≤ 1/23 := by
  linarith only [power_bound a t i,tanh_sq_lt_one (t*a i),
    mul_le_mul_of_nonneg_right (floor_sq ht) (power_nonneg a t i)]

theorem fourth_central (ht : 24/5 ≤ t) (hr : lost a t ≤ 1/50) :
    fourth a ≤ (11/100) * lost a t := by
  have hq : weightedFourth a t ≤ lost a t / 23 := by
    have h : 0 ≤ weightedFourth a t := sum_nonneg fun i _ =>
      mul_nonneg (sq_nonneg _) (power_nonneg _ _ i)
    linarith only [weightedFourth_le a t,mul_le_mul_of_nonneg_right (floor_sq ht) h]
  have h : fourth a ≤ (13/200)*lost a t + weightedFourth a t := by
    rw [fourth,lost,weightedFourth,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro i _
    have h' : a i^2 * tanh (t*a i)^2 ≤ lost a t :=
      single_le_sum (f := fun j => a j^2 * tanh (t*a j)^2)
        (fun _ _ => by positivity) (mem_univ i)
    have hp := power_under a ht i
    unfold power variance at hp ⊢
    have hi : a i^2 ≤ 13/200 := by linarith only [hr,h',hp]
    linarith only [mul_le_mul_of_nonneg_right hi
      (show 0 ≤ a i^2*tanh (t*a i)^2 by positivity)]
  linarith only [h,hq,lost_nonneg a t]

theorem saddle_decay (ha : normSq a = 1) (ht : 24/5 ≤ t) (hr : lost a t ≤ 1/50)
    (hv : lost a t*v^2 ≤ t^2/6) :
    decay a t v + v^2/46 ≤ -(2/5)*v^2 := by
  have h := decay_le a t v
  rw [retained_eq ha] at h
  have hq : weightedFourth a t * v^2 ≤ 1/6 := by
    apply le_of_mul_le_mul_left _ (show 0 < t^2 by linarith only [floor_sq ht])
    linarith only [hv,mul_le_mul_of_nonneg_right (weightedFourth_le a t) (sq_nonneg v)]
  linarith only [h,mul_le_mul_of_nonneg_right hq (sq_nonneg v),
    mul_le_mul_of_nonneg_right hr (sq_nonneg v),sq_nonneg v]

theorem saddle_damping (a : Vec n) (ht : 24/5 ≤ t) (v : ℝ) (i : Fin n) :
    -(v^2/46) ≤ damping (t*a i) (a i*v) := by
  have h := mul_le_mul_of_nonneg_left (sin_sq_le_sq (x := a i*v)) (variance_pos (t*a i)).le
  have hf := power_under a ht i
  unfold power at hf
  unfold damping
  linarith only [h,mul_le_mul_of_nonneg_right hf (sq_nonneg v)]

theorem saddle_center (ha : normSq a = 1) (ht : 24/5 ≤ t)
    (hr : lost a t ≤ 1/50) (hv : lost a t*v^2 ≤ t^2/6) :
    ‖psi a t v - rot (-(drift a t * v / t)) * ↑(bell v)‖ ≤
      lost a t*(3/4*v^2+1/24*v^4)*exp (-(2/5)*v^2) := by
  rw [← shifted_base ha (by linarith only [ht] : 0 < t),psi,← mul_sub,norm_mul,
    rot_norm,one_mul]
  have h := prod_diff (f := fun i => factor (t*a i) (a i*v))
    (g := fun i => baseFactor (t*a i) (a i*v))
    (p := fun i => price (t*a i) (a i*v)) (fun _ => factor_bound _ _)
    (fun _ => baseFactor_bound _ _) (fun _ => factor_diff _ _) (saddle_damping a ht v) univ
  rw [price_sum] at h
  apply h.trans
  have hr₀ := lost_nonneg a t
  apply mul_le_mul _ (exp_le_exp.mpr (saddle_decay ha ht hr hv)) (exp_pos _).le (by positivity)
  linarith only [mul_le_mul_of_nonneg_right (fourth_central ht hr) (by positivity : 0 ≤ v^4),
    show 0 ≤ lost a t*v^4 by positivity]

theorem saddle_product (ha : normSq a = 1) (ht : 24/5 ≤ t)
    (hr : lost a t ≤ 1/50) (hv : lost a t*v^2 ≤ t^2/6) :
    ‖psi a t v - (bell v:ℂ)‖ ≤
      lost a t*(3/4*v^2+1/24*v^4)*exp (-(2/5)*v^2) + t*lost a t* |v| *bell v := by
  have ht₀ : 0 < t := by linarith only [ht]
  let d := -(drift a t * v / t)
  have h := dist_triangle (psi a t v) (rot d * (bell v : ℂ)) (bell v : ℂ)
  simp only [dist_eq_norm] at h
  apply h.trans
  apply add_le_add (saddle_center ha ht hr hv)
  rw [← sub_one_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (bell_pos v)]
  apply mul_le_mul_of_nonneg_right _ (bell_pos v).le
  apply (rot_sub_one _).trans
  unfold d
  rw [abs_neg,abs_div,abs_of_pos ht₀,abs_mul,abs_of_nonneg (drift_nonneg _ _),div_le_iff₀ ht₀]
  linarith only [mul_le_mul_of_nonneg_right (drift_le_lost a t) (abs_nonneg v)]

end SmallCaps.Tilt

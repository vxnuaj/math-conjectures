import SmallCaps.CenterBounds

noncomputable section
namespace SmallCaps.Tilt
open Real Finset MeasureTheory
variable {n : ℕ} {a : Vec n} {t v x b r z : ℝ}


/-! A uniform estimate with the actual cumulant generating function
retained. No small-coefficient assumption enters this estimate. -/

theorem lost_compare (a : Vec n) (t : ℝ) :
    min 1 (t^4 * fourth a) ≤ 5/2 * (t^2 * lost a t) := by
  rcases le_total (1/2) (t^2*lost a t) with h|h
  · linarith only [h,min_le_left (1:ℝ) (t^4*fourth a)]
  apply (min_le_right _ _).trans
  exact (fourth_scale a t).trans (mul_le_mul_of_nonneg_right (by linarith only [h])
    (mul_nonneg (sq_nonneg t) (lost_nonneg a t)))

theorem tanh_cubic (hx : 0 ≤ x) : x - tanh x ≤ x^3/3 := by
  let f := fun y : ℝ => y^3/3-(y-tanh y)
  have h (y : ℝ) : HasDerivAt f (y^2-tanh y^2) y := by
    have h' := hasDerivAt_id' y
    convert (((h'.fun_pow 3).div_const 3).fun_sub (h'.fun_sub (tanh_deriv y))) using 1 <;> try rfl
    unfold variance
    ring
  exact sub_nonneg.mp (from_zero (f := f) h (by simp [f]) (fun _ _ => sub_nonneg.mpr (tanh_le_square _)) hx)

theorem loss_quartic (x : ℝ) : loss x ≤ x^4/12 := by
  have h (y : ℝ) : HasDerivAt (fun y : ℝ => y^4/12-loss y) (y^3/3-(y-tanh y)) y := by
    convert ((((hasDerivAt_id' y).fun_pow 4).div_const 12).fun_sub (loss_deriv y)) using 1 <;> try rfl
    ring
  have hi {y : ℝ} (hy : 0 ≤ y) := from_zero h (by simp [loss])
    (fun _ hz => sub_nonneg.mpr (tanh_cubic hz)) hy
  rcases le_total 0 x with hx|hx
  · exact sub_nonneg.mp (hi hx)
  simpa only [loss,neg_sq,cosh_neg,show (-x)^4=x^4 by ring] using
    (sub_nonneg.mp (hi (neg_nonneg.mpr hx)))

theorem deficit_fourth (a : Vec n) (t : ℝ) : deficit a t ≤ t^4 * fourth a/12 := by
  rw [deficit,fourth,mul_sum,Finset.sum_div]
  apply sum_le_sum
  intro i _
  simpa only [mul_pow] using loss_quartic (t*a i)

theorem fourth_size (ha : normSq a = 1) : 1 ≤ n * fourth a := by
  have h := sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin n => (1:ℝ)) (fun i => a i^2)
  simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_one,← pow_mul,show (2:ℕ)*2=4 by rfl] at h
  rw [← normSq,ha,one_pow] at h
  exact h

theorem drift_penalty (a : Vec n) (ht : 0 < t) :
    13*lost a t + fullPenalty t (0-drift a t) ≤
      (164+8*deficit a t)*deficit a t/t^2 := by
  rw [fullPenalty,penalty,zero_sub,abs_neg,abs_of_nonneg (drift_nonneg _ _),neg_sq]
  have h := drift_upper a t
  have h' := pow_le_pow_left₀ (drift_nonneg a t) h 2
  field_simp
  linarith only [deficit_bound a t,h,h']

theorem moving_lower (ha : normSq a = 1) (ht : 4 ≤ t) :
    (1 - (205+10*deficit a t)*deficit a t/t^2)*normalIntegral t ≤ movedIntegral a t 0 := by
  have ht' : 0 < t := by linarith only [ht]
  have hd := deficit_pos ha ht'
  have hn := normal_lb ht
  rcases le_total (lost a t) (1/3) with h|h
  · apply le_trans _ (moved_bounds ha ht h 0).1
    have h₁ := mul_le_mul_of_nonneg_right (drift_penalty a ht') mass0_pos.le
    have h₂ := mul_le_mul_of_nonneg_left hn
      (show 0 ≤ (205+10*deficit a t)*deficit a t/t^2 by positivity)
    simp only [div_eq_mul_inv] at h₁ h₂ ⊢
    linarith only [h₁,h₂]
  have h₁ : 1 ≤ (205+10*deficit a t)*deficit a t/t^2 := by
    rw [one_le_div (by positivity)]
    linarith only [deficit_bound a t,mul_le_mul_of_nonneg_left h (sq_nonneg t),hd,
      sq_nonneg (deficit a t)]
  apply le_trans (b := 0) (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h₁)
    ((mul_nonneg (by norm_num) mass0_pos.le).trans hn))
  apply nonneg_of_mul_nonneg_right _ (exp_pos (0-deficit a t))
  rw [← moved_cube ha ht']
  exact mul_nonneg (scale_pos ht').le (call_nonneg _ _)

theorem moving_upper (ha : normSq a = 1) (ht : 4 ≤ t) :
    movedIntegral a t 0 ≤ (1 + (205+520*deficit a t)*deficit a t/t^2)*normalIntegral t := by
  have ht' : 0 < t := by linarith only [ht]
  have hd := deficit_pos ha ht'
  have hn := normal_lb ht
  rcases le_total (lost a t) (1/3) with h|h
  · apply (moved_bounds ha ht h 0).2.trans
    have h₁ : 13*lost a t + penalty t (0-drift a t) ≤ 164*deficit a t/t^2 := by
      rw [penalty,zero_sub,abs_neg,abs_of_nonneg (drift_nonneg _ _)]
      field_simp
      linarith only [deficit_bound a t,drift_upper a t]
    have h₂ := mul_le_mul_of_nonneg_left hn
      (show 0 ≤ 205*deficit a t/t^2 by positivity)
    have h₃ : 0 ≤ 520*deficit a t^2/t^2*normalIntegral t :=
      mul_nonneg (by positivity) ((mul_nonneg (by norm_num) mass0_pos.le).trans hn)
    simp only [div_eq_mul_inv] at h₁ h₂ h₃ ⊢
    linarith only [mul_le_mul_of_nonneg_right h₁ mass0_pos.le,h₂,h₃]
  apply (moved_upper ht' a 0).trans
  have h₀ : t^2 ≤ 36*deficit a t := by
    linarith only [deficit_bound a t,mul_le_mul_of_nonneg_left h (sq_nonneg t)]
  have h₁ : 63/50*t ≤ (1 + (205+520*deficit a t)*deficit a t/t^2)*(4/5) := by
    field_simp
    linarith only [sq_nonneg t,hd,sq_nonneg (deficit a t),pow_le_pow_left₀ (sq_nonneg t) h₀ 2,
      mul_le_mul_of_nonneg_right ht (pow_nonneg ht'.le 3)]
  exact (mul_le_mul_of_nonneg_right h₁ mass0_pos.le).trans
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hn (by positivity))

theorem cumulant_bounds (ha : normSq a = 1) (ht : 4 ≤ t) :
    let d := deficit a t
    (1-(205+10*d)*d/t^2)*exp (-d)*normalCall t ≤ call a t ∧
    call a t ≤ (1+(205+520*d)*d/t^2)*exp (-d)*normalCall t := by
  have ht' : 0 < t := by linarith only [ht]
  have hc := moved_cube ha ht' 0
  rw [zero_div,sub_zero,zero_sub] at hc
  have hg : normalIntegral t = scale t * normalCall t := normal_identity ht'
  have hl := moving_lower ha ht
  have hu := moving_upper ha ht
  rw [hg] at hl hu
  dsimp only
  constructor <;> apply le_of_mul_le_mul_left _ (scale_pos ht') <;> rw [hc]
  · linarith only [mul_le_mul_of_nonneg_left hl (exp_pos (-deficit a t)).le]
  linarith only [mul_le_mul_of_nonneg_left hu (exp_pos (-deficit a t)).le]

end SmallCaps.Tilt


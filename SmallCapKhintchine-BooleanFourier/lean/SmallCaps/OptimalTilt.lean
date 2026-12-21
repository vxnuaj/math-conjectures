import SmallCaps.Spread

noncomputable section
namespace SmallCaps.Tilt
open Real Finset MeasureTheory
variable {n : ℕ} {a : Vec n} {t v x b r z : ℝ}


theorem flatLoss_ratio (hn : 0 < n) (t : ℝ) :
    12*flatLoss n t ≤ (t^2/n)*t^2 := by
  have h := mul_le_mul_of_nonneg_left (flatLoss_bound hn t) (by norm_num : (0:ℝ) ≤ 12)
  exact h.trans_eq (by ring)

theorem moved_flat_lower (hn : 0 < n) (ht : 16 ≤ t) (hs : t^2/n ≤ 1/100) :
    (1-14*(t^2/n))*normalIntegral t ≤ movedIntegral (equalRow n) t (flatDrift n t) := by
  have hl := flatLost_bound hn t
  have h := (moved_bounds (equalRow_unit hn) (by linarith only [ht] : 4 ≤ t)
    (by linarith only [hs,hl]) (flatDrift n t)).1
  simp only [flatDrift,fullPenalty,penalty,sub_self,abs_zero,mul_zero,zero_div,
    show (0:ℝ)^2=0 by norm_num,add_zero] at h
  have h₀ := mul_le_mul_of_nonneg_left (normalIntegral_lower' (show 10 ≤ t by linarith only [ht]))
    (show 0 ≤ t^2/n by positivity)
  unfold flatDrift
  linarith only [h,h₀,mul_le_mul_of_nonneg_right hl mass0_pos.le,
    mul_nonneg (show 0 ≤ t^2/n by positivity) mass0_pos.le]

theorem low_penalty (ha : normSq a = 1) (ht : 16 ≤ t) (hs : t^2/n ≤ 1/100) :
    13*lost a t + penalty t (flatDrift n t - drift a t) ≤
      97/100*(3/4*(deficit a t-flatLoss n t) + 15*(t^2/n)) := by
  have ht' : 0 < t := by linarith only [ht]
  have hl : 0 ≤ deficit a t-flatLoss n t := sub_nonneg.mpr
    (flatLoss_min ha ht' (by linarith only [hs]))
  have hn := unit_size ha
  have h₁ := mul_le_mul_of_nonneg_right (show 256 ≤ t^2 by nlinarith only [ht]) hl
  have h₂ : |flatDrift n t-drift a t| ≤ 4*flatLoss n t+4*deficit a t := by
    unfold flatDrift flatLoss
    apply (abs_sub _ _).trans
    rw [abs_of_nonneg (drift_nonneg _ _),abs_of_nonneg (drift_nonneg _ _)]
    exact add_le_add (drift_upper _ _) (drift_upper _ _)
  rw [penalty]
  apply le_of_mul_le_mul_right _ (pow_pos ht' 2)
  rw [add_mul,div_mul_cancel₀ _ (pow_pos ht' 2).ne']
  linarith only [h₁,h₂,deficit_bound a t,flatLoss_ratio hn t,hl,
    show 0 ≤ flatLoss n t from (deficit_pos (equalRow_unit hn) ht').le]

theorem moved_flat_low (ha : normSq a = 1) (ht : 16 ≤ t)
    (hs : t^2/n ≤ 1/100) (hr : lost a t ≤ 1/3) :
    movedIntegral a t (flatDrift n t) ≤
      (1+15*(t^2/n))*exp (3/4*(deficit a t-flatLoss n t))*normalIntegral t := by
  have hn := normalIntegral_lower' (show 10 ≤ t by linarith only [ht])
  have hl : 0 ≤ deficit a t-flatLoss n t := sub_nonneg.mpr
    (flatLoss_min ha (by linarith only [ht]) (by linarith only [hs]))
  have hs₀ : 0 ≤ t^2/n := by positivity
  apply (moved_bounds ha (by linarith only [ht]) hr (flatDrift n t)).2.trans
  apply le_trans (b := (1+15*(t^2/n)+3/4*(deficit a t-flatLoss n t))*normalIntegral t)
  · have h₁ := mul_le_mul_of_nonneg_right (low_penalty ha ht hs) mass0_pos.le
    have h₂ := mul_le_mul_of_nonneg_left hn (show 0 ≤ 3/4*(deficit a t-flatLoss n t) +
      15*(t^2/n) by positivity)
    linarith only [h₁,h₂]
  apply mul_le_mul_of_nonneg_right _ ((mul_nonneg (by norm_num) mass0_pos.le).trans hn)
  apply le_trans _ (mul_le_mul_of_nonneg_left (add_one_le_exp _) (by positivity))
  linarith only [mul_nonneg hs₀ hl]

theorem large_exp (ht : 16 ≤ t) : 13/10*t ≤ exp (3*t^2/160) := by
  apply le_trans _ (taylorFive_le (by positivity))
  unfold taylorFive
  have ht' : 0 ≤ t := by linarith only [ht]
  linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) ht 3) ht',
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) ht 5) ht',
    sq_nonneg t,show 0 ≤ t^4 by positivity,show 0 ≤ t^6 by positivity,
    show 0 ≤ t^8 by positivity,show 0 ≤ t^10 by positivity,ht']

theorem moved_flat_high (ha : normSq a = 1) (ht : 16 ≤ t)
    (hs : t^2/n ≤ 1/100) (hr : 1/3 ≤ lost a t) :
    movedIntegral a t (flatDrift n t) ≤
      (1+15*(t^2/n))*exp (3/4*(deficit a t-flatLoss n t))*normalIntegral t := by
  have ht₀ : 0 < t := by linarith only [ht]
  have h : 3*t^2/160 ≤ 3/4*(deficit a t-flatLoss n t) := by
    linarith only [deficit_bound a t,mul_le_mul_of_nonneg_left hr (sq_nonneg t),
      mul_le_mul_of_nonneg_right hs (sq_nonneg t),flatLoss_ratio (unit_size ha) t,sq_nonneg t]
  apply (moved_upper ht₀ _ _).trans
  apply le_trans _ (mul_le_mul ((large_exp ht).trans ((exp_le_exp.mpr h).trans
    (le_mul_of_one_le_left (exp_pos _).le (le_add_of_nonneg_right (by positivity)))))
    (normalIntegral_lower' (by linarith only [ht] : 10 ≤ t))
    (mul_nonneg (by norm_num) mass0_pos.le) (by positivity))
  linarith only [mul_nonneg ht₀.le mass0_pos.le]

end SmallCaps.Tilt


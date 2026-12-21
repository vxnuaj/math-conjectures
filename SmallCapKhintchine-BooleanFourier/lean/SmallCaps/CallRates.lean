import SmallCaps.CallError

noncomputable section
namespace SmallCaps.Tilt
open Real Finset MeasureTheory
variable {n : ℕ} {a : Vec n} {t v x b r z : ℝ}


/-! The relative shortfall changes scale at t⁴ q = 1. -/

theorem small_loss_scalar {d : ℝ} (hd : 0 < d) (ht : 4 ≤ t) :
    1-(1-(205+10*d)*d/t^2)*exp (-d) ≤ 14*d := by
  have h₁ : (205+10*d)*exp (-d) ≤ 205 := by
    rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
    linarith only [add_one_le_exp d,hd]
  have h₂ : (205+10*d)*d/t^2 * exp (-d) ≤ 13*d := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by nlinarith only [ht] : 0 < t^2)]
    linarith only [mul_le_mul_of_nonneg_right h₁ hd.le,
      mul_le_mul_of_nonneg_left (show 16 ≤ t^2 by nlinarith only [ht]) hd.le,hd]
  linarith only [h₂,add_one_le_exp (-d)]

theorem gap_upper (ha : normSq a = 1) (ht : 4 ≤ t) :
    normalCall t - call a t ≤ 7/6 * min 1 (t^4 * fourth a) * normalCall t := by
  have hn := normalCall_pos ht
  rcases le_total 1 (t^4 * fourth a) with h|h
  · rw [min_eq_left h]
    linarith only [hn,call_nonneg a t]
  rw [min_eq_right h]
  have hd := deficit_pos ha (show 0 < t by linarith)
  have hb : 1 - (1-(205+10*deficit a t)*deficit a t/t^2)*exp (-deficit a t) ≤
      7/6 * (t^4 * fourth a) := (small_loss_scalar hd ht).trans
    (by linarith only [deficit_fourth a t])
  linarith only [(cumulant_bounds ha ht).1,mul_le_mul_of_nonneg_right hb hn.le]

theorem gap_short (ha : normSq a = 1) (hx : 263/60 ≤ x) (hx' : x ≤ 10) :
    min 1 (x^4 * fourth a)/16000 * normalCall x ≤ normalCall x - call a x := by
  obtain ⟨t,ht,hu,he⟩ := strike_exists hx
  have ht' : 0 < t := by linarith only [ht]
  have hn := normalCall_pos (show 4 ≤ x by linarith only [hx])
  have hl : x ≤ t := by rw [← he,strike]; exact sub_le_self _ (by positivity)
  have hf : 0 ≤ fourth a := by unfold fourth; positivity
  have h : min 1 (x^4 * fourth a) ≤ min 1 (t^4 * fourth a) :=
    min_le_min le_rfl (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by linarith only [hx]) hl _) hf)
  have hb : min 1 (x^4 * fourth a)/16000 ≤ lost a t/50 := by
    have h₂ : t^2 ≤ 121 := by nlinarith only [ht,hu,hx']
    linarith only [h,lost_compare a t,lost_nonneg a t,
      mul_le_mul_of_nonneg_right h₂ (lost_nonneg a t)]
  have hc : call a (strike t) ≤ (1-lost a t/50)*normalCall (strike t) := relative_call ha ht
  rw [he] at hc
  linarith only [hc,mul_le_mul_of_nonneg_right hb hn.le]

theorem gap_long_low (ha : normSq a = 1) (ht : 10 ≤ t) (hr : lost a t ≤ 1/3) :
    walkIntegral a t ≤ exp (deficit a t) *
      ((1-min 1 (t^4 * fourth a)/16000)*normalIntegral t) := by
  have ht₀ : 0 < t := by linarith only [ht]
  have hd := deficit_pos ha ht₀
  have hh := contrast_integral ha ht hr (contrast_int ht₀ a)
  rw [contrast_eq ht₀] at hh
  have hb : 37/5*lost a t + 8*deficit a t/t^2 ≤ 968/1000*deficit a t := by
    have h₂ : 100 ≤ t^2 := by nlinarith only [ht]
    have h₃ : 8*deficit a t/t^2 ≤ 8*deficit a t/100 :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) h₂
    linarith only [h₃,deficit_bound a t,mul_le_mul_of_nonneg_right h₂ (lost_nonneg a t)]
  have h₁ := mul_le_mul_of_nonneg_right hb mass0_pos.le
  have h₂ := mul_le_mul_of_nonneg_left (normalIntegral_lower' ht) hd.le
  have hn := (mul_pos (by norm_num) mass0_pos).trans_le (normalIntegral_lower' ht)
  let m := min 1 (t^4 * fourth a)
  have hm : m ≤ 1 := min_le_left _ _
  have hs : m ≤ 30*deficit a t := by
    unfold m
    linarith only [lost_compare a t,deficit_bound a t]
  have h₃ : 1 + 484/485*deficit a t ≤ exp (deficit a t)*(1-m/16000) := by
    apply le_trans _ (mul_le_mul_of_nonneg_right (add_one_le_exp (deficit a t))
      (show 0 ≤ 1-m/16000 by linarith only [hm]))
    linarith only [hs,mul_le_mul_of_nonneg_left hm hd.le,hd]
  rw [← mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_right h₃ hn.le)
  linarith only [hh,h₁,h₂]

theorem gap_long_high (a : Vec n) (ht : 10 ≤ t) (hr : 1/3 ≤ lost a t) :
    walkIntegral a t ≤ exp (deficit a t) *
      ((1-min 1 (t^4 * fourth a)/16000)*normalIntegral t) := by
  have ht₀ : 0 < t := by linarith only [ht]
  have he : 7/5*t ≤ exp (deficit a t) := by
    apply (exp_threshold ht).trans (exp_le_exp.mpr _)
    linarith only [deficit_bound a t,mul_le_mul_of_nonneg_left hr (sq_nonneg t)]
  have hm : 5/2 ≤ mass0 := by
    apply le_of_sq_le_sq _ mass0_pos.le
    rw [mass0_sq]
    linarith only [pi_gt_d2]
  have h₁ : 99/100 ≤ 1-min 1 (t^4*fourth a)/16000 := by
    linarith only [min_le_left (1:ℝ) (t^4*fourth a)]
  have h := mul_le_mul he (mul_le_mul h₁ (normalIntegral_lower' ht)
    (mul_nonneg (by norm_num) mass0_pos.le) (by linarith only [h₁]))
    (by have := mass0_pos; positivity) (exp_pos _).le
  apply (walkIntegral_upper ht₀ a).trans
  apply le_trans _ h
  linarith only [mul_le_mul_of_nonneg_left hm ht₀.le,mul_lt_mul_of_pos_left pi_lt_d2 ht₀,ht₀]

theorem gap_lower (ha : normSq a = 1) (ht : 263/60 ≤ t) :
    min 1 (t^4 * fourth a)/16000 * normalCall t ≤ normalCall t - call a t := by
  rcases le_total t 10 with h|h
  · exact gap_short ha ht h
  have hu : walkIntegral a t ≤ exp (deficit a t) *
      ((1-min 1 (t^4 * fourth a)/16000)*normalIntegral t) := by
    rcases le_total (lost a t) (1/3) with hr|hr
    · exact gap_long_low ha h hr
    exact gap_long_high a h hr
  rw [← inv_mul_le_iff₀ (exp_pos _),← exp_neg] at hu
  have ht' : 0 < t := by linarith only [ht]
  rw [cube_integral ha ht',normal_identity ht'] at hu
  apply le_of_mul_le_mul_left _ (scale_pos ht')
  unfold call normalCall
  linarith only [hu]

theorem call_stability (ha : normSq a = 1) (ht : 263/60 ≤ t) :
    min 1 (t^4 * fourth a)/16000 ≤ 1 - call a t/normalCall t ∧
    1 - call a t/normalCall t ≤ 7/6 * min 1 (t^4 * fourth a) := by
  have h : 4 ≤ t := by linarith only [ht]
  have hn := normalCall_pos h
  rw [show 1 - call a t/normalCall t = (normalCall t-call a t)/normalCall t by
    rw [sub_div,div_self hn.ne']]
  exact ⟨(le_div_iff₀ hn).mpr (gap_lower ha ht),(div_le_iff₀ hn).mpr (gap_upper ha h)⟩

end SmallCaps.Tilt


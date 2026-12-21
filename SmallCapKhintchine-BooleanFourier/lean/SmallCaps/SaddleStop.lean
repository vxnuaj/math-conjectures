import SmallCaps.SaddleInversion

noncomputable section
namespace SmallCaps.Tilt
open Real Finset MeasureTheory
variable {n : ℕ} {a : Vec n} {t v x b r z : ℝ}

theorem spectral_gap (ht : 24/5 ≤ t) (ha : normSq a = 1) :
    exp (-deficit a t)*walkAt a t + lost a t / 50 * mass0 ≤ normalAt t := by
  have ht' : 0 < t := by linarith only [ht]
  have hi : Integrable (fun v => (adjusted t v * psi a t v).re) := (adjusted_int ht' a).re
  have hm : Integrable (fun v => modProduct a t v - modBell t v) :=
    (modProduct_int ht' a).sub (modBell_int ht')
  have hw : Integrable (fun v => exp (-deficit a t)*(adjusted t v * psi a t v).re -
      (adjusted t v).re*bell v) := (hi.const_mul _).sub (normalAt_re_int ht')
  have h : Integrable (phasePrice a t) := hw.sub hm
  have hh := integral_mono h (bill_int.const_mul (lost a t)) (phase_bound ha ht)
  unfold phasePrice at hh
  rw [integral_sub hw hm, integral_sub (hi.const_mul _) (normalAt_re_int ht'),
    integral_sub (modProduct_int ht' a) (modBell_int ht'),integral_const_mul,
    integral_const_mul,← modMass,← walkAt,← normalAt] at hh
  linarith only [hh,mul_le_mul_of_nonneg_left bill_integral (lost_nonneg a t),
    saddle_average ht ha]

theorem normalAt_le (ht : 0 < t) : normalAt t ≤ mass0 := by
  apply le_trans _ (modMass_upper ht)
  exact integral_mono (normalAt_re_int ht) (modBell_int ht) fun v =>
    mul_le_mul_of_nonneg_right ((Complex.re_le_norm _).trans_eq (adjusted_norm t v)) (bell_pos v).le

theorem relative_call (ha : normSq a = 1) (ht : 24/5 ≤ t) :
    E (fun x => max (lin a x-strike t) 0) ≤
    (1 - lost a t/50) * gaussian (fun z => max (z-strike t) 0) := by
  have ht' : 0 < t := by linarith only [ht]
  have h := spectral_gap ht ha
  have h' := mul_le_mul_of_nonneg_left (normalAt_le ht') (lost_nonneg a t)
  rw [adjusted_cube ha ht',adjusted_normal ht'] at h
  rw [adjusted_normal ht'] at h'
  apply le_of_mul_le_mul_left _ (scaleAt_pos ht')
  linarith only [h,h']

theorem strike_exists (hx : 263/60 ≤ x) :
    ∃ t : ℝ, 24/5 ≤ t ∧ t ≤ x+1 ∧ strike t = x := by
  have he : 24/5 ≤ x+1 := by linarith only [hx]
  have hc : ContinuousOn strike (Set.Icc (24/5) (x+1)) := by
    unfold strike
    exact continuousOn_id.sub (continuousOn_const.div continuousOn_id
      (fun y hy => ne_of_gt (show 0 < y by linarith only [hy.1])))
  have h₀ : strike (24/5) ≤ x := by unfold strike; linarith only [hx]
  have h₁ : x ≤ strike (x+1) := by
    have hu : 2/(x+1) ≤ 1 := (div_le_one (by linarith only [hx])).mpr (by linarith only [hx])
    unfold strike
    linarith only [hu]
  obtain ⟨t,ht,ht'⟩ := intermediate_value_Icc he hc (Set.mem_Icc.mpr ⟨h₀,h₁⟩)
  exact ⟨t,ht.1,ht.2,ht'⟩

theorem strict_call (ha : normSq a = 1) (hx : 263/60 ≤ x) :
    E (fun y => max (lin a y-x) 0) < gaussian (fun z => max (z-x) 0) := by
  obtain ⟨t,ht,_,rfl⟩ := strike_exists hx
  have ht' : 0 < t := by linarith only [ht]
  have h := spectral_gap ht ha
  rw [adjusted_cube ha ht',adjusted_normal ht'] at h
  apply lt_of_mul_lt_mul_left _ (scaleAt_pos ht').le
  exact (lt_add_of_pos_right _ (mul_pos (div_pos (lost_pos ha ht') (by norm_num)) mass0_pos)).trans_le h

end SmallCaps.Tilt

namespace SmallCaps

theorem stopSaddle : Stop (263/60) :=
  scaled_stop_at (by norm_num) (fun {_} _ ha _ ht => Tilt.strict_call ha ht)

end SmallCaps

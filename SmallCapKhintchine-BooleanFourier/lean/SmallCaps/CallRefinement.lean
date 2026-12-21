import SmallCaps.CenterBounds

noncomputable section
namespace SmallCaps.Tilt
open Real Finset MeasureTheory Filter Topology
variable {n : ℕ} {a : Vec n} {t : ℝ}

/-! The improved centered estimate at large tilts is uniform in the
location of the strike. Subtract the phase charge from centralCost. -/

theorem strong_L1 (ha : normSq a = 1) (ht : 10 ≤ t) (hr : lost a t ≤ 1/3) :
    (∫ v, normError a t v) ≤ 37/5 * lost a t * mass0 := by
  have ht' : 0 < t := by linarith only [ht]
  let F := fun v => centralCost a t v - 8*deficit a t/t^2 * (v^2*bell v)
  have he (v : ℝ) : F v = (3/4*lost a t*v^2+3/8*fourth a*v^4)*exp (-(3/10)*v^2) := by
    unfold F centralCost
    ring
  have hi : Integrable F := (central_integrable a t).sub (bell_sq_integrable.const_mul _)
  have hp (v : ℝ) : 0 ≤ F v := by
    rw [he]
    have := lost_nonneg a t
    unfold fourth
    positivity
  have hF : (∫ v, F v) ≤ 31/10*lost a t*mass0 := by
    unfold F
    rw [integral_sub (central_integrable a t) (bell_sq_integrable.const_mul _),
      integral_const_mul,bell_sq_integral]
    linarith only [central_integral ht hr]
  have h (v : ℝ) : normError a t v ≤ F v + tailCost a t v := by
    rcases le_total (lost a t*v^2) (t^2/6) with h|h
    · apply le_trans _ (le_add_of_nonneg_right (tailCost_nonneg _ _ _))
      rw [he]
      exact (mul_le_of_le_one_left (norm_nonneg _) (weight_le ht' v)).trans (central_product ha ht hr h)
    exact (normError_tail ha ht' hr h).trans (le_add_of_nonneg_left (hp v))
  have hj := normError_int ht' a
  apply le_of_tendsto (intervalIntegral_tendsto_integral hj
    (tendsto_neg_atTop_atBot (G := ℝ)) tendsto_id)
  filter_upwards [eventually_ge_atTop (0:ℝ)] with R hR
  have hn := (tailCost_cont a ht').intervalIntegrable (μ := volume) (-R) R
  apply (intervalIntegral.integral_mono_on (neg_le_self hR) hj.intervalIntegrable
    (hi.intervalIntegrable.add hn) (fun v _ => h v)).trans
  rw [intervalIntegral.integral_add hi.intervalIntegrable hn]
  have hu := (full_bound (neg_le_self hR) hi hp).trans hF
  linarith only [hu,tail_integral ha ht hr hR]

theorem strong_moved_bounds (ha : normSq a = 1) (ht : 10 ≤ t)
    (hr : lost a t ≤ 1/3) (z : ℝ) :
    normalIntegral t - (37/5*lost a t + fullPenalty t (z-drift a t))*mass0 ≤
      movedIntegral a t z ∧
    movedIntegral a t z ≤ normalIntegral t + (37/5*lost a t + penalty t (z-drift a t))*mass0 := by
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
  constructor <;> linarith only [hl,hu,strong_L1 ha ht hr]

end SmallCaps.Tilt

import Covering.Growing

/-! Uniformity up to an explicit joint growth regime. -/
open Real Filter Topology
noncomputable section
namespace Cube

theorem growing (q n d l t : ℕ → ℕ)
    (h : ∀ᶠ i in atTop, 2 ≤ q i ∧ l i < d i ∧ d i ≤ n i ∧
      0 < t i ∧ t i ≤ number (q i) (d i) (l i))
    (hd : Tendsto (fun i => log (d i) / ((q i:ℝ)^13 * (1+log (q i)))) atTop atTop)
    (ht : Tendsto (fun i => (t i:ℝ) / ((q i:ℝ)^9*(d i:ℝ)^2)) atTop atTop) :
    Tendsto (fun i => quotient (q i) (n i) (d i) (l i) (t i)) atTop (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro x hx
  obtain ⟨r,hr,he⟩ := precision hx
  filter_upwards [h,hd.eventually_ge_atTop (8*(r:ℝ)^13*(r+1)),
    ht.eventually_ge_atTop ((r:ℝ)^9)] with i hi h1 h2
  obtain ⟨hq,hl,hn,_,hu⟩ := hi
  have hq' : 0 < q i := by omega
  have hd' : 0 < d i := by omega
  haveI : NeZero (q i) := ⟨hq'.ne'⟩
  have hh := log_natCast_nonneg (q i)
  rw [le_div_iff₀ (by positivity)] at h1 h2
  have hs : start r (q i) ≤ d i := by
    have hB := scale_pos hr hq
    have h0 : (0:ℝ) < start r (q i) :=
      Nat.cast_pos.mpr (Nat.mul_pos hB (Nat.add_pos_left (Nat.pow_pos hB) _))
    exact Nat.cast_le.mp ((log_le_log_iff h0 (Nat.cast_pos.mpr hd')).mp
      ((start_log hr hq).trans h1))
  have h3 : scale r (q i)^9*(d i)^2 ≤ t i := by
    rw [scale,mul_pow,mul_assoc]; exact_mod_cast h2
  obtain ⟨ha,hb⟩ := ratio_finite hr hq hl hn hs h3 hu
  rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr ha)]
  linarith

end Cube

import EvenKhintchine.Rigidity

noncomputable section
namespace EK.Cube.Mixture
open Finset Real Filter Topology
variable {n m : ℕ} {p : ℝ}

private theorem tangent {x z r : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z) (hr : 1 < r) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), z^r + r*z^(r-1)*(x-z) + d*(x-z)^2 ≤ x^r := by
  by_cases he : x = z
  · simp [he]
  have hd := Real.hasDerivAt_rpow_const (x:=z) (.inr hr.le)
  have h : z^r + r*z^(r-1)*(x-z) < x^r := by
    rcases lt_or_gt_of_ne he with h|h
    · have h1 := (strictConvexOn_rpow hr).slope_lt_of_hasDerivAt hx hz h hd
      rw [slope_def_field,div_lt_iff₀ (sub_pos.mpr h)] at h1
      linarith
    · have h1 := (strictConvexOn_rpow hr).lt_slope_of_hasDerivAt hz hx h hd
      rw [slope_def_field,lt_div_iff₀ (sub_pos.mpr h)] at h1
      linarith
  have ht : Tendsto (fun d => z^r + r*z^(r-1)*(x-z) + d*(x-z)^2) (𝓝[>] 0)
      (𝓝 (z^r + r*z^(r-1)*(x-z))) := by
    simpa only [zero_mul,add_zero] using
      (show ContinuousWithinAt (fun d => z^r + r*z^(r-1)*(x-z) + d*(x-z)^2)
        (Set.Ioi 0) 0 by fun_prop).tendsto
  exact (ht.eventually (gt_mem_nhds h)).mono fun _ hd => le_of_lt hd

/-- The positive coefficient may depend on the particular decomposition. -/
theorem positive (M : Mixture n (Fin m)) (hp : 2 < p) :
    ∃ d : ℝ, 0 < d ∧ M.mass p + d * M.variance ≤ M.mean (fun i => moment (M.a i) p) := by
  have h : ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ i s, M.z s^(p/2) + M.linearTerm (p/2) i s +
      d * M.dev i s ^ 2 ≤ (value (M.a i) s ^ 2) ^ (p/2) := by
    exact eventually_all.mpr fun i => eventually_all.mpr fun s =>
      tangent (sq_nonneg _) (M.z_nn s) (by linarith)
  obtain ⟨d,hd,hd'⟩ := (h.and (show ∀ᶠ d in 𝓝[>] (0:ℝ), 0 < d from self_mem_nhdsWithin)).exists
  refine ⟨d,hd',?_⟩
  have hb := M.mean_mono fun i => avg_mono (hd i)
  simp only [avg_add,avg_mul,avg_pow,M.mean_add,M.mean_mul,M.mean_const] at hb
  have h0 : M.mean (fun i => avg (M.linearTerm (p/2) i)) = 0 := M.linear_cancel _
  simp only [h0,add_zero] at hb
  exact hb

end EK.Cube.Mixture

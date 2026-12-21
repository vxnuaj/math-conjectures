import EvenKhintchine.FourRate

noncomputable section
namespace EK
open Finset Real Set Filter Topology

def ent (x : ℝ) := x*log x

/-- Equality for an affine entropy comparison forces vanishing curvature at zero.
The zero-base condition permits zero weights and identically zero terms. -/
theorem entropy_path {ι : Type} [Fintype ι] (w x d : ι → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ x i + d i)
    (hz : ∀ i, x i = 0 → w i = 0 ∨ d i = 0)
    (h0 : ∑ i, w i * d i * (log (x i)+1) = 0)
    (hs : ∀ z ∈ Ioo (0:ℝ) 1, ∀ t : ℝ, 0 < t →
      0 ≤ ∑ i, (w i * d i ^ 2) / (t + (x i + z * d i)))
    (he : (∑ i, w i * ent (x i)) = ∑ i, w i * ent (x i+d i)) :
    ∑ i, w i * d i ^ 2 / x i = 0 := by
  let u := fun i (z : ℝ) => x i + z*d i
  let f := fun z => ∑ i, w i * ent (u i z)
  let g := fun z => ∑ i, w i * d i * (log (u i z)+1)
  let v := fun z => ∑ i, w i * d i ^ 2 / u i z
  have hg0 : g 0 = 0 := by simpa [g,u] using h0
  have hfg (z : ℝ) (hz' : z ∈ Ico (0:ℝ) 1) :
      HasDerivAt f (g z) z ∧ HasDerivAt g (v z) z := by
    have hh (i) : HasDerivAt (fun y => w i * ent (u i y))
        (w i * d i * (log (u i z)+1)) z ∧
        HasDerivAt (fun y => w i * d i * (log (u i y)+1)) (w i*d i^2 / u i z) z := by
      rcases (hx i).eq_or_lt with h|h
      · rcases hz i h.symm with h'|h' <;> simp [u,h',hasDerivAt_const]
      have hk : 0 < u i z := by
        unfold u
        linarith [mul_pos (sub_pos.mpr hz'.2) h,mul_nonneg hz'.1 (hy i)]
      have hu : HasDerivAt (u i) (d i) z := by
        simpa [u] using ((hasDerivAt_id' z).mul_const (d i)).const_add (x i)
      constructor
      · convert! ((hasDerivAt_mul_log hk.ne').comp z hu).const_mul (w i) using 1
        ring
      · convert! (((hu.log hk.ne').add_const 1).const_mul (w i*d i)) using 1
        ring
    exact ⟨HasDerivAt.fun_sum fun i _ => (hh i).1,HasDerivAt.fun_sum fun i _ => (hh i).2⟩
  have hm : MonotoneOn g (Ico 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ico ..)
    · exact fun z hz' => (hfg z hz').2.continuousAt.continuousWithinAt
    · exact fun z hz' => (hfg z (interior_subset hz')).2.differentiableAt.differentiableWithinAt
    rw [interior_Ico]
    intro z hz'
    rw [(hfg z ⟨hz'.1.le,hz'.2⟩).2.deriv]
    let A := fun t : ℝ => ∑ i, w i*d i^2 / (t+u i z)
    have hc : ContinuousAt A 0 := by
      change Tendsto A (𝓝 0) (𝓝 (A 0))
      apply tendsto_finsetSum
      intro i _
      change ContinuousAt (fun t : ℝ => w i*d i^2 / (t+u i z)) 0
      by_cases h : x i = 0
      · rcases hz i h with h'|h' <;> simp [h',continuousAt_const]
      have hh : 0 < u i z := by
        unfold u
        linarith [mul_pos (sub_pos.mpr hz'.2) (lt_of_le_of_ne (hx i) (Ne.symm h)),
          mul_nonneg hz'.1.le (hy i)]
      exact continuousAt_const.div (continuousAt_id.add continuousAt_const)
        (by simpa using hh.ne')
    have ha : 0 ≤ A 0 := ge_of_tendsto (hc.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ))))
      (eventually_mem_nhdsWithin.mono fun t ht => hs z hz' t ht)
    simpa [A,v] using ha
  have hf : MonotoneOn f (Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc ..)
    · apply Continuous.continuousOn
      apply continuous_finsetSum
      exact fun i _ => continuous_const.mul (continuous_mul_log.comp (show Continuous (u i) by
        unfold u; fun_prop))
    · rw [interior_Icc]
      exact fun z hz' => (hfg z ⟨hz'.1.le,hz'.2⟩).1.differentiableAt.differentiableWithinAt
    rw [interior_Icc]
    intro z hz'
    rw [(hfg z ⟨hz'.1.le,hz'.2⟩).1.deriv,← hg0]
    exact hm ⟨le_rfl,zero_lt_one⟩ ⟨hz'.1.le,hz'.2⟩ hz'.1.le
  have he' : f 0 = f 1 := by simpa [f,u] using he
  have hz' : ∀ z ∈ Ioo (0:ℝ) 1, g z = 0 := by
    intro z h
    have hh : f =ᶠ[𝓝 z] fun _ => f 0 := by
      filter_upwards [Ioo_mem_nhds h.1 h.2] with a ha
      exact le_antisymm ((hf (Ioo_subset_Icc_self ha) (right_mem_Icc.mpr zero_le_one)
        ha.2.le).trans he'.ge) (hf (left_mem_Icc.mpr zero_le_one) (Ioo_subset_Icc_self ha) ha.1.le)
    exact (hfg z ⟨h.1.le,h.2⟩).1.unique ((hasDerivAt_const z _).congr_of_eventuallyEq hh)
  have hgv := (hfg 0 ⟨le_rfl,zero_lt_one⟩).2.tendsto_slope_zero_right
  have hv : v 0 = 0 := tendsto_nhds_unique hgv (tendsto_const_nhds.congr' (by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds zero_lt_one)] with t ht hu
    simp [hg0,hz' t ⟨ht,hu⟩]))
  simpa [v,u] using hv
end EK

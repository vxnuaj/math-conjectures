import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.IntegralRepresentation
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

noncomputable section
namespace EK
open MeasureTheory Filter Set Real Topology
variable {ι : Type} [Fintype ι]

/-- Stieltjes transform comparison for a finite signed atomic measure.
A positive total mass gives strictness at large parameters. -/
theorem strict_stieltjes (c x : ι → ℝ) {r : ℝ} (hr : r ∈ Ioo 1 2)
    (hx : ∀ i, 0 ≤ x i) (hz : ∀ i, x i = 0 → c i = 0)
    (hm : 0 < ∑ i, c i)
    (hs : ∀ t : ℝ, 0 < t → 0 ≤ ∑ i, c i / (t + x i)) :
    0 < ∑ i, c i * (x i) ^ (r-2) := by
  have hq : r-1 ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hr.1], by linarith [hr.2]⟩
  let f := fun i t => c i / x i * rpowIntegrand₀₁ (r-1) t (x i)
  have hi (i) (_ : i ∈ Finset.univ) : Integrable (f i) (volume.restrict (Ioi 0)) :=
    (integrableOn_rpowIntegrand₀₁_Ioi hq (hx i)).integrable.const_mul _
  have he (t : ℝ) (ht : 0 < t) : (∑ i, f i t) = t^(r-2) * ∑ i, c i / (t+x i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold f
    rw [rpowIntegrand₀₁_eq_pow_div hq ht.le (hx i), show r-1-1 = r-2 by ring]
    rcases (hx i).eq_or_lt with h|h
    · simp [hz i h.symm]
    · field_simp
  have htend : Tendsto (fun t : ℝ => ∑ i, c i / (1 + x i / t)) atTop (𝓝 (∑ i, c i)) := by
    apply tendsto_finsetSum
    intro i _
    simpa [Pi.div_def] using (tendsto_const_nhds (x := c i)).div
      ((tendsto_const_nhds (x := (1:ℝ))).add (tendsto_const_nhds.div_atTop
        (f := fun _ : ℝ => x i) tendsto_id)) (by norm_num)
  obtain ⟨a,ha⟩ := eventually_atTop.1 ((htend.eventually (lt_mem_nhds hm)).and
    (eventually_gt_atTop 0))
  have hh : 0 < ∫ t in Ioi (0:ℝ), ∑ i, f i t := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae _ (integrable_finsetSum _ hi)]
    · apply lt_of_lt_of_le (show 0 < volume (Ioi a) by simp) (measure_mono _)
      intro t ht
      obtain ⟨h1,h2⟩ := ha t (le_of_lt ht)
      refine ⟨?_,h2⟩
      change 0 < t at h2
      change (∑ i, f i t) ≠ 0
      rw [he _ h2]
      apply ne_of_gt
      apply mul_pos (Real.rpow_pos_of_pos h2 _)
      apply pos_of_mul_pos_right _ h2.le
      rw [Finset.mul_sum]
      convert! h1 using 1
      apply Finset.sum_congr rfl
      intro i _
      have := hx i
      field_simp
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      change 0 ≤ ∑ i, f i t
      rw [he t ht]
      exact mul_nonneg (rpow_pos_of_pos ht _).le (hs t ht)
  rw [integral_finsetSum _ hi] at hh
  apply pos_of_mul_pos_left _ (integral_rpowIntegrand₀₁_one_pos hq).le
  rw [Finset.sum_mul]
  convert! hh using 1
  apply Finset.sum_congr rfl
  intro i _
  unfold f
  rw [integral_const_mul, integral_rpowIntegrand₀₁_eq_rpow_mul_const hq (hx i)]
  rcases (hx i).eq_or_lt with h|h
  · simp [hz i h.symm]
  · rw [show r-2 = r-1-1 by ring, rpow_sub_one h.ne']
    ring


/-- Compare two families along affine paths. The second derivative is
strictly positive by the resolvent comparison. -/
theorem power_path (w x d : ι → ℝ) {r : ℝ} (hr : r ∈ Ioo 1 2)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ x i + d i)
    (h0 : ∑ i, w i * d i * (x i) ^ (r-1) = 0)
    (hm : 0 < ∑ i, w i * d i ^ 2)
    (hs : ∀ z ∈ Ioo (0:ℝ) 1, ∀ t : ℝ, 0 < t →
      0 ≤ ∑ i, (w i * d i ^ 2) / (t + (x i + z * d i))) :
    (∑ i, w i * (x i)^r) < ∑ i, w i * (x i + d i)^r := by
  have hr1 := hr.1
  have hr2 : 0 < r - 1 := by linarith
  let u := fun i z => x i + z * d i
  let f := fun z : ℝ => ∑ i, w i * (u i z)^r
  let g := fun z : ℝ => ∑ i, w i * d i * (u i z)^(r-1)
  have hpos (z : ℝ) (hz : z ∈ Ioo (0:ℝ) 1) (i) :
      0 < u i z ∨ d i = 0 ∧ x i = 0 := by
    have h1 := mul_nonneg (sub_nonneg.mpr hz.2.le) (hx i)
    have h2 := mul_nonneg hz.1.le (hy i)
    unfold u
    by_cases hh : 0 < x i
    · left; linarith [mul_pos (sub_pos.mpr hz.2) hh]
    by_cases hk : 0 < x i + d i
    · left; linarith [mul_pos hz.1 hk]
    exact Or.inr ⟨by linarith [hx i,hy i],by linarith [hx i]⟩
  have hd (b a : ℝ) (z : ℝ) (hz : z ∈ Ioo (0:ℝ) 1) (i) :
      HasDerivAt (fun y => b * (u i y)^a) (a * (b * d i * (u i z)^(a-1))) z := by
    rcases hpos z hz i with h|⟨h,k⟩
    · have hu : HasDerivAt (u i) (d i) z := by
        simpa [u] using ((hasDerivAt_id' z).mul_const (d i)).const_add (x i)
      convert! (hu.rpow_const (p:=a) (Or.inl h.ne')).const_mul b using 1
      ring
    · simp only [u,h,mul_zero,add_zero,zero_mul]
      exact hasDerivAt_const z _
  have hg : StrictMonoOn g (Icc (0:ℝ) 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc ..)
    · unfold g u; apply Continuous.continuousOn; fun_prop (disch := positivity)
    rw [interior_Icc]
    intro z hz
    have hg' : HasDerivAt g ((r-1) * ∑ i, w i * d i ^ 2 * (u i z)^(r-2)) z := by
      rw [Finset.mul_sum]
      apply HasDerivAt.fun_sum
      intro i _
      convert! hd (w i * d i) (r-1) z hz i using 1
      ring_nf
    rw [hg'.deriv]
    apply mul_pos hr2
    apply strict_stieltjes _ _ hr _ _ hm (hs z hz)
    · intro i
      rcases hpos z hz i with h|⟨h,k⟩
      · exact h.le
      · simp [h,k]
    · intro i hi
      rcases hpos z hz i with h|⟨h,k⟩
      · exact (h.ne' hi).elim
      · simp [h]
  have hf : StrictMonoOn f (Icc (0:ℝ) 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc ..)
    · unfold f u; apply Continuous.continuousOn; fun_prop (disch := linarith)
    rw [interior_Icc]
    intro z hz
    have hf' : HasDerivAt f (r*g z) z := by
      unfold g
      rw [Finset.mul_sum]
      exact HasDerivAt.fun_sum fun i _ => hd (w i) r z hz i
    rw [hf'.deriv]
    have hz0 : g 0 = 0 := by simpa [g,u] using h0
    exact mul_pos (by linarith) (hz0 ▸ hg (left_mem_Icc.mpr zero_le_one)
      (Ioo_subset_Icc_self hz) hz.1 : 0 < g z)
  simpa [f,u] using hf (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_lt_one

end EK

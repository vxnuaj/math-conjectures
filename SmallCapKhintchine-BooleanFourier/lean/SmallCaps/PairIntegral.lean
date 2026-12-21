import SmallCaps.CosProduct

noncomputable section
namespace SmallCaps
open Real Filter Topology MeasureTheory Set

/-! Pairing the frequencies t and π−t after integration by parts. -/

def pairWeight (t : ℝ) := (π-t)/sin t
def pairDensity (t : ℝ) := (sin t+(π-t)*cos t)/sin t^2

theorem pairWeight_deriv {t : ℝ} (ht : t ∈ Ioo 0 π) :
    HasDerivAt pairWeight (-pairDensity t) t := by
  convert ((hasDerivAt_id' t).const_sub π).fun_div (hasDerivAt_sin t)
    (sin_pos_of_mem_Ioo ht).ne' using 1 <;> try rfl
  unfold pairDensity
  ring

theorem mul_cos_le_sin {t : ℝ} (hl : 0 ≤ t) (hu : t ≤ π) : t*cos t ≤ sin t := by
  let F (x : ℝ) := sin x - x*cos x
  have hd (x : ℝ) : HasDerivAt F (x*sin x) x := by
    convert (hasDerivAt_sin x).fun_sub ((hasDerivAt_id' x).fun_mul
      (hasDerivAt_cos x)) using 1 <;> try rfl
    ring
  have hm : MonotoneOn F (Icc 0 π) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact (continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt).continuousOn
    · exact fun x _ => (hd x).differentiableAt.differentiableWithinAt
    intro x hx
    rw [(hd x).deriv]
    have hx' := interior_subset hx
    exact mul_nonneg hx'.1 (sin_nonneg_of_mem_Icc hx')
  have h := hm (left_mem_Icc.mpr pi_pos.le) ⟨hl,hu⟩ hl
  simpa [F] using h

theorem pairDensity_order {t : ℝ} (ht : t ∈ Ioc 0 (π/2)) :
    0 ≤ pairDensity (π-t) ∧ pairDensity (π-t) ≤ pairDensity t := by
  obtain ⟨hl,hu⟩ := ht
  unfold pairDensity
  rw [sin_pi_sub,cos_pi_sub,sub_sub_cancel]
  have hc := cos_nonneg_of_mem_Icc (x := t) ⟨by linarith,hu⟩
  constructor
  · apply div_nonneg _ (sq_nonneg _)
    linarith [mul_cos_le_sin hl.le (by linarith)]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  linarith [mul_nonneg pi_pos.le hc]

theorem pairWeight_zero {F : ℝ → ℝ} (h₀ : F 0 = 0) (h : HasDerivAt F 0 0) :
    Tendsto (fun t => pairWeight t * F t) (𝓝[>] 0) (𝓝 0) := by
  have hr : Tendsto (fun t => t⁻¹ * F t) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa [h₀,smul_eq_mul] using h.tendsto_slope_zero.mono_left (nhdsGT_le_nhdsNE 0)
  have hs : Tendsto sinc (𝓝[>] 0) (𝓝 1) := by
    simpa using (continuous_sinc.continuousAt (x := 0)).continuousWithinAt (s := Ioi 0) |>.tendsto
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hx := ((tendsto_const_nhds (x := π)).sub ht).mul (hr.div hs one_ne_zero)
  rw [zero_div,mul_zero] at hx
  refine hx.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT pi_pos] with t ht
  have hp := sin_pos_of_mem_Ioo ht
  rw [pairWeight,Pi.div_apply,sinc_of_ne_zero ht.1.ne']
  have hne := ht.1.ne'
  field_simp

theorem pairWeight_pi {F : ℝ → ℝ} (h : ContinuousAt F π) :
    Tendsto (fun t => pairWeight (π-t)*F (π-t)) (𝓝[>] 0) (𝓝 (F π)) := by
  have hs : Tendsto sinc (𝓝[>] 0) (𝓝 1) := by
    simpa using (continuous_sinc.continuousAt (x := 0)).continuousWithinAt (s := Ioi 0) |>.tendsto
  have ht : Tendsto (fun t : ℝ => π-t) (𝓝[>] 0) (𝓝 π) := by
    simpa using ((tendsto_const_nhds (x := π)).sub
      (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)) (a := 0))))
  have hx := (hs.inv₀ one_ne_zero).mul (h.tendsto.comp ht)
  rw [inv_one,one_mul] at hx
  refine hx.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT pi_pos] with t ht
  simp [pairWeight,sinc_of_ne_zero ht.1.ne',sin_pi_sub]


theorem paired_integral {F D : ℝ → ℝ} (hf : ∀ t, HasDerivAt F (D t) t)
    (hc : Continuous D) (h₀ : F 0 = 0) (hd : D 0 = 0)
    (hi : IntervalIntegrable (fun t => pairWeight t * D t) volume 0 π)
    (hl : ∀ t ∈ Ioo 0 (π/2), 0 ≤ F t)
    (hp : ∀ t ∈ Ioo 0 (π/2), 0 ≤ F t + F (π-t)) :
    F π ≤ ∫ t in (0:ℝ)..π, pairWeight t * D t := by
  let P (x : ℝ) := ∫ t in (0:ℝ)..x, pairWeight t * D t
  let H (x : ℝ) := P x - pairWeight x * F x
  let J (x : ℝ) := H x - H (π-x)
  have Pc : ContinuousOn P (Icc 0 π) := by
    have h' : IntegrableOn (fun t => pairWeight t * D t) (uIcc 0 π) := by
      rw [uIcc_of_le pi_pos.le]
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le pi_pos.le).mp hi
    simpa [uIcc_of_le pi_pos.le] using intervalIntegral.continuousOn_primitive_interval h'
  have Ph (x : ℝ) (hx : x ∈ Ioo 0 π) : HasDerivAt P (pairWeight x * D x) x := by
    have Hm : ∀ t ∈ Ioo 0 π, ContinuousAt (fun t => pairWeight t * D t) t :=
      fun t ht => (pairWeight_deriv ht).continuousAt.mul hc.continuousAt
    exact intervalIntegral.integral_hasDerivAt_right (hi.mono_set (uIcc_subset_uIcc left_mem_uIcc
      (by rw [uIcc_of_le pi_pos.le]; exact Ioo_subset_Icc_self hx)))
      (ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioo Hm _ hx) (Hm _ hx)
  have Hh (x : ℝ) (hx : x ∈ Ioo 0 π) : HasDerivAt H (pairDensity x * F x) x := by
    convert (Ph x hx).fun_sub ((pairWeight_deriv hx).fun_mul (hf x)) using 1 <;> try rfl
    ring
  have Jh (x : ℝ) (hx : x ∈ Ioc 0 (π/2)) : HasDerivAt J
      (pairDensity x * F x + pairDensity (π-x) * F (π-x)) x := by
    obtain ⟨h₁,h₂⟩ := hx
    have h₃ := Hh x ⟨h₁,by linarith⟩
    have h₄ := Hh (π-x) ⟨by linarith,by linarith⟩
    convert h₃.fun_sub (h₄.comp x ((hasDerivAt_id' x).const_sub π)) using 1 <;> try rfl
    ring
  have hm : MonotoneOn J (Ioc 0 (π/2)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioc _ _)
    · exact fun x hx => (Jh x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (Jh x (interior_subset hx)).differentiableAt.differentiableWithinAt
    intro x hx
    rw [(Jh x (interior_subset hx)).deriv]
    rw [interior_Ioc] at hx
    obtain ⟨h₁,h₂⟩ := pairDensity_order (Ioo_subset_Ioc_self hx)
    linarith only [mul_nonneg h₁ (hp _ hx),mul_nonneg (sub_nonneg.mpr h₂) (hl _ hx)]
  have hle : ∀ᶠ x in 𝓝[>] (0:ℝ), J x ≤ 0 := by
    filter_upwards [Icc_mem_nhdsGT (half_pos pi_pos),self_mem_nhdsWithin] with x hx hx'
    have h := hm ⟨hx',hx.2⟩ (right_mem_Ioc.mpr (half_pos pi_pos)) hx.2
    simpa [J,show π - π/2 = π/2 by ring] using h
  have hP₀ : Tendsto P (𝓝[>] 0) (𝓝 (P 0)) :=
    (Pc 0 (left_mem_Icc.mpr pi_pos.le)).mono_left
      (nhdsWithin_le_of_mem (Icc_mem_nhdsGT pi_pos))
  have ht : Tendsto (fun t : ℝ => π-t) (𝓝[>] 0) (𝓝[Icc 0 π] π) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · simpa using ((tendsto_const_nhds (x := π)).sub
        (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)) (a := 0))))
    filter_upwards [Icc_mem_nhdsGT pi_pos] with t ht
    exact ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
  have hPπ := (Pc π (right_mem_Icc.mpr pi_pos.le)).tendsto.comp ht
  have h0 := pairWeight_zero h₀ (by simpa only [hd] using hf 0)
  have hπ := pairWeight_pi (hf π).continuousAt
  have h := le_of_tendsto ((hP₀.sub h0).sub (hPπ.sub hπ)) hle
  have h0' : P 0 = 0 := by simp [P]
  change F π ≤ P π
  linarith only [h,h0']

end SmallCaps


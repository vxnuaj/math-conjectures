import SmallCaps.InverseTheorem

noncomputable section
namespace SmallCaps.QI
open Real Finset Filter Topology MeasureTheory
variable {n : ℕ} {d : Vec n} {t b B : ℝ}

/-! The scalar integral representation used for the two interpolation
profiles. Both endpoint limits are taken before integration by parts. -/

theorem density_product_int (o : Bool) (y : ℝ) :
    IntervalIntegrable (fun t => density o t*(1-cos (y*t))) volume 0 π := by
  have hi : IntegrableOn (fun _ : ℝ => 12*y^2+648) (Set.Ioo 0 π) volume :=
    (continuous_const.integrableOn_Icc (a := (0:ℝ)) (b := π)).mono_set Set.Ioo_subset_Icc_self
  have hc : ContinuousOn (fun t => density o t*(1-cos (y*t))) (Set.Ioo 0 π) := by
    have hd : ContinuousOn pairDensity (Set.Ioo 0 π) := by
      refine ContinuousOn.div (by fun_prop) (by fun_prop) ?_
      intro t ht
      exact (sq_pos_of_pos (sin_pos_of_mem_Ioo ht)).ne'
    cases o <;> simp only [density,Bool.false_eq_true,if_false,if_true] <;> fun_prop
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le pi_pos.le]
  apply Integrable.mono' hi (hc.aestronglyMeasurable measurableSet_Ioo)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sub_nonneg.mpr (cos_le_one _))]
  rcases le_total t (1/2) with h|h
  · linarith only [mul_le_mul_of_nonneg_left (one_sub_sq_div_two_le_cos (x := y*t))
        (abs_nonneg (density o t)),mul_le_mul_of_nonneg_right (density_low o ht.1 h) (sq_nonneg y)]
  linarith only [mul_le_mul_of_nonneg_left (neg_one_le_cos (y*t)) (abs_nonneg (density o t)),
    density_high o h ht.2,ht.1,pi_lt_four,sq_nonneg y]

theorem profile_integral (o : Bool) (y : ℝ) :
    profile o y = 2*(1-sign o)/π^2 +
      2/π^2 * ∫ t in (0:ℝ)..π, density o t*(1-cos (y*t)) := by
  let f := fun t : ℝ => 1-cos (y*t)
  have hf (t : ℝ) : HasDerivAt f (y*sin (y*t)) t := by
    convert (((hasDerivAt_id' t).const_mul y).cos.const_sub 1) using 1 <;> try rfl
    ring
  have hi := (wave_integrable o y).const_mul y
  have hj := density_product_int o y
  have hd (t : ℝ) (ht : t ∈ Set.Ioo 0 π) :
      HasDerivAt (fun t => kernel o t*f t)
        (y*(kernel o t*sin (y*t))-density o t*(1-cos (y*t))) t := by
    convert (kernel_deriv o ht).fun_mul (hf t) using 1 <;> try rfl
    unfold f
    ring
  have h0 := pairWeight_zero (F := f) (by simp [f]) (by simpa using hf 0)
  have he : Tendsto (fun t => π-t) (𝓝[<] π) (𝓝[>] (0:ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using (tendsto_const_nhds (x := π)).sub
        (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Set.Iio π) (a := π)))
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (show 0 < π-t from sub_pos.mpr (show t < π from ht))
  have hπ := (pairWeight_pi (hf π).continuousAt).comp he
  simp only [Function.comp_def,sub_sub_cancel] at hπ
  have hl : Tendsto (fun t => kernel o t*f t) (𝓝[>] 0) (𝓝 0) := by
    have hm := h0.mul ((mirror_cont o).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    rw [zero_mul] at hm
    exact hm.congr' (Eventually.of_forall fun t => by unfold kernel; ring)
  have hr : Tendsto (fun t => kernel o t*f t) (𝓝[<] π) (𝓝 (-sign o*f π)) := by
    have hm := hπ.mul ((mirror_cont o).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    rw [mirror_pi,mul_comm] at hm
    exact hm.congr' (Eventually.of_forall fun t => by unfold kernel; ring)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto pi_pos hd (hi.sub hj) hl hr
  rw [intervalIntegral.integral_sub hi hj,intervalIntegral.integral_const_mul,wave_integral] at h
  unfold f at h
  rw [profile,osc]
  rw [mul_comm y π] at h
  field_simp
  linarith only [h]

theorem exact_contact (o : Bool) (x : ℝ) :
    2*osc o x/(3*π^2) ≤ denom o x*gap o x ∧
    denom o x*gap o x ≤ 2*osc o x/π^2 := by
  suffices ∀ y : ℝ, 0 ≤ y →
      2*osc o y/(3*π^2) ≤ denom o y*gap o y ∧
      denom o y*gap o y ≤ 2*osc o y/π^2 by
    rcases le_total 0 x with h|h
    · exact this x h
    simpa only [gap_neg,osc_neg,denom,abs_neg] using this (-x) (neg_nonneg.mpr h)
  intro y hy
  rcases hy.eq_or_lt with rfl|hp
  · cases o <;> simp [denom,gap_zero,osc,sign]
    field_simp
    norm_num
  obtain ⟨hl,hu⟩ := bias_bound o hp
  rw [gap_pos_formula o hp]
  cases o <;> simp only [pot,denom,if_true,Bool.false_eq_true,if_false,abs_of_pos hp] at *
    <;> constructor <;> field_simp at * <;> linarith only [hl,hu]

theorem even_cusp {y : ℝ} (hy : |y| ≤ 1/2) :
    |y|/8 ≤ gap false y ∧ gap false y ≤ 8*|y| := by
  refine ⟨?_, small_even y⟩
  by_cases h0 : y = 0
  · simp [h0,gap_zero,osc,sign]
  have hx : |π*y| ≤ 2 := by
    rw [abs_mul,abs_of_pos pi_pos]
    linarith only [pi_lt_four,mul_le_mul_of_nonneg_left hy pi_pos.le]
  have hu := Tilt.cos_upper (abs_nonneg (π*y))
  rw [cos_abs,sq_abs,Even.pow_abs (show Even 4 by decide)] at hu
  have hx2 := pow_le_pow_left₀ (abs_nonneg _) hx 2
  rw [sq_abs] at hx2
  have hh : (π*y)^2/3 ≤ 1-cos (π*y) := by
    linarith only [hu,mul_le_mul_of_nonneg_right hx2 (sq_nonneg (π*y))]
  have hl := (exact_contact false y).1
  simp only [osc,sign,denom,Bool.false_eq_true,if_false,one_mul] at hl
  rw [div_le_iff₀ (by positivity)] at hl
  apply le_of_mul_le_mul_left _ (show 0 < 3*π^2*|y| *(1+|y|) by positivity)
  have hk : π^2*y^2*|y| ≤ π^2*y^2*(1/2) := mul_le_mul_of_nonneg_left hy (by positivity)
  rw [show 3*π^2*|y| *(1+|y|)*(|y|/8) = 3*π^2*y^2*(1+|y|)/8 by
    rw [← sq_abs y]; ring]
  linarith only [hk,hl,hh,show 0 ≤ π^2*y^2 by positivity]

theorem Row.average_error (H : Row d B) (hb : b = 1/4 ∨ b = π) :
    |average d b 0-B*Tilt.mass0| ≤ 60000000000*B^2 := by
  rw [abs_le]
  refine ⟨by linarith only [H.central_average hb],?_⟩
  have hp : 0 < b := by rcases hb with h|h <;> linarith [pi_pos]
  have hc : Continuous (fun t => tent b t*cubeCos d t) := (tent_cont _).mul (cubeCos_cont d)
  have hw : ∀ t ∈ Set.Icc (-b) b,
      tent b t*cubeCos d t ≤ 1*QI.normal B 0 t + 5000000000*fees B 0 π (-π) t := by
    intro t ht
    have hf := (fee_mem H.pos 0 π (-π) t).1
    have hg := fees_pos H.pos 0 π (-π) t
    rcases le_total |t| (1/2) with h|h
    · have ha : cubeCos d t ≤ QI.normal B 0 t + 2000000*fee B 0 t := by
        rw [fee_zero,normal_zero]
        linarith only [(abs_le.mp (H.normal h)).2,
          mul_le_mul_of_nonneg_right (mul_le_of_le_one_right H.pos.le H.one) (bump_pos (t/B)).le]
      apply (mul_le_mul_of_nonneg_left ha (tent_pos hp ht)).trans
      have hs := mul_le_of_le_one_left (add_nonneg (normal_pos B 0 t).le
        (mul_nonneg (by norm_num : (0:ℝ) ≤ 2000000) (fee_pos H.pos 0 t).le)) (tent_le hp t)
      linarith only [hs,hf,hg]
    have hu : |t| ≤ b := abs_le.mpr ht
    have he : b = π := hb.resolve_left (by linarith)
    subst b
    have hs := H.far (w := 0) (by simp [normSq]) h hu
    rw [shifted_zero] at hs
    linarith only [(abs_le.mp hs).2,hg,normal_pos B 0 t]
  simp only [average,zero_add]
  linarith only [budget_upper hc H.pos hp zero_le_one (by norm_num : (0:ℝ) ≤ 5000000000) hw]

end SmallCaps.QI

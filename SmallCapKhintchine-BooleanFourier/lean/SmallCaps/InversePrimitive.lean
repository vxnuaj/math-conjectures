import SmallCaps.InverseKernel

noncomputable section
namespace SmallCaps.QI
open Real Finset Filter Topology MeasureTheory
variable {n k j m : ℕ} {x y z t a b r h s u v B c : ℝ} {o : Bool} {d e w : Vec n}

open Set

def barrier (B t : ℝ) :=
  1000000000000*B^2*(arctan (t/B)-arctan ((π-t)/B))

theorem barrier_deriv (hb : 0 < B) (t : ℝ) : HasDerivAt (barrier B) (speed B t) t := by
  have hd := hasDerivAt_id' t
  have h1 := (hasDerivAt_arctan (t/B)).comp t (hd.div_const B)
  have h2 := (hasDerivAt_arctan ((π-t)/B)).comp t ((hd.const_sub π).div_const B)
  convert (h1.fun_sub h2).const_mul (1000000000000*B^2) using 1 <;> try rfl
  unfold speed bump
  field_simp
  ring

theorem barrier_span (B : ℝ) : barrier B π - barrier B 0 ≤ 4000000000000*B^2 := by
  simp only [barrier,sub_self,zero_div,arctan_zero,sub_zero]
  linarith only [mul_le_mul_of_nonneg_left
    (show arctan (π/B) ≤ 2 by linarith only [arctan_lt_pi_div_two (π/B),pi_lt_four]) (sq_nonneg B)]

theorem slope_barrier {F D : ℝ → ℝ} (hb : 0 < B)
    (hd : ∀ t ∈ Ioo 0 π, HasDerivAt F (D t) t)
    (hu : ∀ t ∈ Ioo 0 π, D t ≤ speed B t)
    (ha : Tendsto F (𝓝[>] 0) (𝓝 a))
    (hb' : Tendsto (fun t => F (π-t)) (𝓝[>] 0) (𝓝 b)) :
    b-a ≤ 4000000000000*B^2 := by
  let g := fun t => barrier B t - F t
  have hg (t : ℝ) (ht : t ∈ Ioo 0 π) : HasDerivAt g (speed B t-D t) t :=
    (barrier_deriv hb t).fun_sub (hd t ht)
  have hm : MonotoneOn g (Ioo 0 π) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioo _ _)
    · exact fun t ht => (hg t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hg t (interior_subset ht)).differentiableAt.differentiableWithinAt
    intro t ht
    rw [(hg t (interior_subset ht)).deriv]
    exact sub_nonneg.mpr (hu _ (interior_subset ht))
  have hl : ∀ᶠ t in 𝓝[>] (0:ℝ), g t ≤ g (π-t) := by
    filter_upwards [Ioo_mem_nhdsGT (half_pos pi_pos)] with t ht
    exact hm ⟨ht.1,by linarith [ht.2,pi_pos]⟩ ⟨by linarith [ht.2,pi_pos],by linarith [ht.1]⟩
      (by linarith [ht.2,pi_pos])
  have h0 : Tendsto (barrier B) (𝓝[>] 0) (𝓝 (barrier B 0)) :=
    (barrier_deriv hb 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hp : Tendsto (fun t : ℝ => π-t) (𝓝[>] 0) (𝓝 π) := by
    simpa using ((tendsto_const_nhds (x := π)).sub
      (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)) (a := 0))))
  have hπ := (barrier_deriv hb π).continuousAt.tendsto.comp hp
  have he := le_of_tendsto_of_tendsto (h0.sub ha) (hπ.sub hb') hl
  linarith only [he,barrier_span B]

theorem abs_barrier {F D : ℝ → ℝ} (hb : 0 < B)
    (hd : ∀ t ∈ Ioo 0 π, HasDerivAt F (D t) t)
    (hu : ∀ t ∈ Ioo 0 π, |D t| ≤ speed B t)
    (ha : Tendsto F (𝓝[>] 0) (𝓝 a))
    (hb' : Tendsto (fun t => F (π-t)) (𝓝[>] 0) (𝓝 b)) :
    |b-a| ≤ 4000000000000*B^2 := by
  rw [abs_sub_le_iff]
  refine ⟨slope_barrier hb hd (fun t ht => (le_abs_self _).trans (hu t ht)) ha hb',?_⟩
  have hh := slope_barrier (F := fun t => -F t) (D := fun t => -D t) hb
    (fun t ht => (hd t ht).fun_neg) (fun t ht => (neg_le_abs _).trans (hu t ht)) ha.neg hb'.neg
  linarith only [hh]


theorem primitive {F D : ℝ → ℝ} (hb : 0 < B) (hf : ∀ t, HasDerivAt F (D t) t)
    (hc : Continuous D) (h₀ : F 0 = 0) (hd : D 0 = 0)
    (hi : IntervalIntegrable (fun t => kernel o t * D t) volume 0 π)
    (hw : ∀ t ∈ Ioo 0 π, |density o t*F t| ≤ speed B t) :
    |(∫ t in (0:ℝ)..π, kernel o t * D t) + sign o * F π| ≤ 4000000000000*B^2 := by
  let P (x : ℝ) := ∫ t in (0:ℝ)..x, kernel o t * D t
  let H (x : ℝ) := P x - kernel o x * F x
  have Pc : ContinuousOn P (Icc 0 π) := by
    have h' : IntegrableOn (fun t => kernel o t * D t) (uIcc 0 π) := by
      rw [uIcc_of_le pi_pos.le]
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le pi_pos.le).mp hi
    simpa [uIcc_of_le pi_pos.le] using intervalIntegral.continuousOn_primitive_interval h'
  have Ph (x : ℝ) (hx : x ∈ Ioo 0 π) : HasDerivAt P (kernel o x * D x) x := by
    have Hm : ∀ t ∈ Ioo 0 π, ContinuousAt (fun t => kernel o t * D t) t :=
      fun t ht => (kernel_deriv o ht).continuousAt.mul hc.continuousAt
    exact intervalIntegral.integral_hasDerivAt_right (hi.mono_set (uIcc_subset_uIcc left_mem_uIcc
      (by rw [uIcc_of_le pi_pos.le]; exact Ioo_subset_Icc_self hx)))
      (ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioo Hm _ hx) (Hm _ hx)
  have Hh (x : ℝ) (hx : x ∈ Ioo 0 π) : HasDerivAt H (density o x * F x) x := by
    convert (Ph x hx).fun_sub ((kernel_deriv o hx).fun_mul (hf x)) using 1 <;> try rfl
    ring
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
  have h1 := (mirror_cont o).continuousAt.tendsto.comp (ht.mono_right nhdsWithin_le_nhds)
  have h2 : Tendsto (mirror o) (𝓝[>] 0) (𝓝 (mirror o 0)) :=
    (mirror_cont o).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hL : Tendsto H (𝓝[>] 0) (𝓝 0) := by
    have he := hP₀.sub (h0.mul h2)
    rw [zero_mul,sub_zero,show P 0=0 by simp [P]] at he
    apply he.congr'
    filter_upwards with t
    unfold H kernel
    ring
  have hR : Tendsto (fun t => H (π-t)) (𝓝[>] 0) (𝓝 (P π+sign o*F π)) := by
    have he := hPπ.sub (hπ.mul h1)
    rw [mirror_pi,mul_neg,sub_neg_eq_add,mul_comm (F π)] at he
    apply he.congr'
    filter_upwards with t
    simp only [H,kernel,Function.comp_apply]
    ring
  simpa only [sub_zero] using abs_barrier hb Hh hw hL hR

end SmallCaps.QI


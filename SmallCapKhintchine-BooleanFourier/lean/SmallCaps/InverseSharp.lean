import SmallCaps.InverseExponent

noncomputable section
namespace SmallCaps.QI
open Real Finset Filter Topology MeasureTheory
variable {n k j m : ℕ} {x y z t a b r h s u v B c : ℝ} {o : Bool} {A d e w : Vec n} {p : Fin n → ℤ}

theorem necessary_test (hb : 0 < b) (h : Necessary o b) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ t : ℝ, 0 < t → t ≤ 1/4 →
      min (1/2) ((t/2)^b) ≤ C*profileLoss o t := by
  obtain ⟨C,τ,hc,hτ,H⟩ := h
  refine ⟨C,hc,?_⟩
  intro t ht hu
  obtain ⟨hq,hg⟩ := prof_limit o ht.le (by linarith only [hu])
  have he := (hg.add (hq.sqrt.const_mul C)).const_mul C
  rw [sqrt_zero,mul_zero,add_zero] at he
  apply ge_of_tendsto he
  filter_upwards [hq.eventually_le_const hτ,
    (pert_ratio o t).eventually_const_le (by norm_num : (1:ℝ)/2<1),
    (pert_ratio o t).eventually_le_const (by norm_num : (1:ℝ)<2)] with i hi h₁ h₂
  obtain ⟨r,hr,p,_,hl⟩ := H _ (pert_norm (widths_pos o i) t) hi
  exact (pert_floor (widths_pos o i) ht hu hb h₁ h₂ hr p).trans hl

theorem sufficient_test (h : Sufficient o b) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ t : ℝ, 0 < t → t ≤ 1/4 → profileLoss o t ≤ C*t^b := by
  obtain ⟨C,τ,hc,hτ,H⟩ := h
  refine ⟨C,hc,?_⟩
  intro t ht hu
  obtain ⟨hq,hg⟩ := prof_limit o ht.le (by linarith only [hu])
  have he := ((((pert_ratio o t).sub_const 1).abs.add_const (t^b)).add hq.sqrt).const_mul C
  rw [sub_self,abs_zero,zero_add,sqrt_zero,add_zero] at he
  apply le_of_tendsto_of_tendsto hg he
  filter_upwards [hq.eventually_le_const hτ] with i hi
  have hh := H _ (pert_norm (widths_pos o i) t) hi _ (rad_pos (widths_pos o i) t)
    _ (base_parity (widths_parity o i))
  rw [expense,pert_error (widths_pos o i) ht.le,sqrt_sq ht.le] at hh
  exact hh

theorem smaller_power (hx : 0 < x) (c : ℝ) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), c*t^x < 1 := by
  have hh := (show Tendsto (fun t : ℝ => t) (𝓝 0) (𝓝 0) from tendsto_id).rpow_const_nhds_zero hx
  have he := hh.const_mul c
  rw [mul_zero] at he
  exact (he.eventually_lt_const zero_lt_one).filter_mono nhdsWithin_le_nhds

theorem necessary_index (hb : 0 < b) (h : Necessary o b) : index o ≤ b := by
  by_contra! he
  obtain ⟨C,hc,H⟩ := necessary_test hb h
  have hp := sub_pos.mpr he
  have hm : Tendsto (fun t : ℝ => (t/2)^b) (𝓝[>] 0) (𝓝 0) := by
    have hu : Tendsto (fun t : ℝ => t/2) (𝓝[>] 0) (𝓝 0) := by
      simpa only [id_eq,zero_div] using (show Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) from
        tendsto_id.mono_left nhdsWithin_le_nhds).div_const (2:ℝ)
    exact hu.rpow_const_nhds_zero hb
  obtain ⟨t,ht,h1,h2,h3⟩ := (eventually_mem_nhdsWithin.and
    ((eventually_le_nhds (by norm_num : (0:ℝ)<1/4)).filter_mono nhdsWithin_le_nhds |>.and
    ((hm.eventually_le_const (by norm_num : (0:ℝ)<1/2)).and
    (smaller_power hp (4*C*2^b))))).exists
  change 0 < t at ht
  have h4 := H t ht h1
  rw [min_eq_right h2,div_rpow ht.le (by norm_num)] at h4
  have h5 := (div_le_iff₀ (by positivity : 0 < (2:ℝ)^b)).mp h4
  rw [rpow_sub ht] at h3
  have h6 := mul_lt_mul_of_pos_right h3 (show 0 < t^b by positivity)
  rw [mul_assoc,div_mul_cancel₀ _ (by positivity)] at h6
  linarith only [h6,h5,mul_le_mul_of_nonneg_left (profileLoss_est o ht
    (by linarith only [h1])).2 (show 0 ≤ C*2^b from mul_nonneg
      (by linarith only [hc]) (by positivity))]

theorem sufficient_index (h : Sufficient o b) : b ≤ index o := by
  by_contra! he
  obtain ⟨C,_,H⟩ := sufficient_test h
  obtain ⟨t,ht,h1,h2⟩ := (eventually_mem_nhdsWithin.and
    ((eventually_le_nhds (by norm_num : (0:ℝ)<1/4)).filter_mono nhdsWithin_le_nhds |>.and
      (smaller_power (sub_pos.mpr he) C))).exists
  change 0 < t at ht
  rw [rpow_sub ht] at h2
  have h3 := mul_lt_mul_of_pos_right h2 (show 0 < t^index o by positivity)
  rw [mul_assoc,div_mul_cancel₀ _ (by positivity)] at h3
  linarith only [h3,H t ht h1,(profileLoss_est o ht (by linarith only [h1])).1,
    show 0 < t^index o by positivity]


/-- Even if the two inequalities may use different constants and cutoffs,
the Euclidean exponent is forced for each sign. -/
theorem sharp_index (o : Bool) (hb : 0 < b) :
    (Necessary o b ∧ Sufficient o b) ↔ b = (if o then 2 else 1) := by
  constructor
  · exact fun h => le_antisymm (sufficient_index h.2) (necessary_index hb h.1)
  change b = index o → _
  rintro rfl
  unfold Necessary Sufficient
  simp_rw [expense_eq]
  exact ⟨⟨500000000000000,1/10000,by norm_num,by norm_num,
      fun _ ha hu => (quantitative_inverse_explicit _ ha hu o).1⟩,
    ⟨500000000000000,1/10000,by norm_num,by norm_num,
      fun _ ha hu => (quantitative_inverse_explicit _ ha hu o).2⟩⟩

end SmallCaps.QI


import SmallCaps.MassValues

/-! Conversion at the moving intersection of the two even costs and
selection of finite witnesses for relative asymptotics. -/
noncomputable section
namespace SmallCaps.Grid
open Real Filter Topology
variable {ι : Type*} {F : Filter ι} {xₙ : ι → ℝ} {kₙ : ι → ℕ}

theorem lowerLaw_scale {x t : ℝ} (hx : 0 < x) (ht : t ≤ 2) :
    lowerLaw x t / √x =
      min (4/3*√t) (evenCost*(x^(1/5:ℝ)*(2-t))^(5/8:ℝ)) := by
  rw [lowerLaw,div_eq_iff (by positivity),mul_comm (min _ _),mul_min_of_nonneg _ _ (by positivity)]
  congr 1
  · rw [sqrt_mul hx.le]
    ring
  rw [mul_rpow hx.le (sub_nonneg.mpr ht),mul_rpow (by positivity) (sub_nonneg.mpr ht),
    ← rpow_mul hx.le, sqrt_eq_rpow]
  have he : x^(5/8:ℝ) = x^(1/(2:ℝ))*x^((1/5:ℝ)*(5/8)) := by
    rw [← rpow_add hx]
    norm_num
  rw [he]
  ring

theorem mass_transition [F.IsCountablyGenerated] {l : ℝ} (hl : 0 < l)
    (hx : Tendsto xₙ F atTop)
    (hk : ∀ᶠ i in F, Even (kₙ i) ∧ 0 ≤ xₙ i-kₙ i ∧ xₙ i-kₙ i ≤ 2)
    (hb : Tendsto (fun i => (xₙ i)^(1/5:ℝ)*(2-(xₙ i-kₙ i))) F (𝓝 l)) :
    Tendsto (fun i => optimum false (xₙ i)/√(xₙ i)) F
      (𝓝 (min (4/3*√2) (evenCost*l^(5/8:ℝ)))) := by
  have he := hx.eventually (eventually_gt_atTop 0)
  have ht : Tendsto (fun i => xₙ i-kₙ i) F (𝓝 2) := by
    have hy : Tendsto (fun i => 2-(xₙ i-kₙ i)) F (𝓝 0) := by
      apply (hb.div_atTop ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/5)).comp hx)).congr'
      filter_upwards [he] with i hi
      exact mul_div_cancel_left₀ _ (by simpa using (show (xₙ i)^(1/5:ℝ) ≠ 0 by positivity))
    simpa only [sub_sub_cancel,sub_zero] using hy.const_sub 2
  have hu : Tendsto (fun i => xₙ i*(2-(xₙ i-kₙ i))) F atTop := by
    apply (Tendsto.atTop_mul_pos hl
      ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 4/5)).comp hx) hb).congr'
    filter_upwards [he] with i hi
    simp only [Function.comp_apply, ← mul_assoc, ← rpow_add hi]
    norm_num
  have ha := fixed_even hx hk (Tendsto.atTop_mul_pos (by norm_num) hx ht) hu
  have hf := (ht.sqrt.const_mul (4/3)).min
    ((hb.rpow_const (p:=5/8) (.inl hl.ne')).const_mul evenCost)
  rw [← one_mul (min _ _)]
  apply (ha.limit.mul hf).congr'
  filter_upwards [he,hk,ha.pos] with i hi hki hp
  rw [← lowerLaw_scale hi hki.2.2,← mul_div_assoc,div_mul_cancel₀ _ hp.ne']

theorem Envelope.realized {x b : ℕ → ℝ} {o : Bool}
    (ha : Envelope o x b atTop) (hx : Tendsto x atTop atTop) :
    ∃ z : ℕ → ℝ, (∀ᶠ i in atTop, z i ∈ costsAt o (x i)) ∧
      Tendsto (fun i => z i/b i) atTop (𝓝 1) := by
  have hw (i : ℕ) : ∃ z : ℝ, 1 ≤ x i → 0 < b i →
      z ∈ costsAt o (x i) ∧ optimum o (x i) ≤ z ∧
        z < optimum o (x i)+b i/(i+1) := by
    by_cases h : 1 ≤ x i ∧ 0 < b i
    · have hp := h.2
      obtain ⟨z,hz⟩ := (costs_glb h.1 o).exists_between
        (show optimum o (x i) < optimum o (x i)+b i/(i+1) from lt_add_of_pos_right _ (by positivity))
      exact ⟨z,fun _ _ => hz⟩
    exact ⟨0,fun h₁ h₂ => (h ⟨h₁,h₂⟩).elim⟩
  choose z hz using hw
  have hu := (hx.eventually (eventually_ge_atTop 1)).and ha.pos
  refine ⟨z,hu.mono fun i hi => (hz i hi.1 hi.2).1,?_⟩
  have hh := ha.limit.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ))
  rw [add_zero] at hh
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' ha.limit hh
  · filter_upwards [hu] with i hi
    exact div_le_div_of_nonneg_right (hz i hi.1 hi.2).2.1 hi.2.le
  filter_upwards [hu] with i hi
  have hp := hi.2
  have h := (div_le_div_of_nonneg_right (hz i hi.1 hp).2.2.le hp.le)
  apply h.trans_eq
  rw [add_div]
  congr 1
  field_simp

theorem fourth_eq_pair (m : ℕ) (a : ℝ) :
    fourth (fun i => a*ripple 2 m i) = 2*moment (fun i => a*ripple 2 m i)^4 := by
  rw [moment_mul, ripple_moment, mul_one,Even.pow_abs (by decide : Even (4:ℕ))]
  simp only [fourth,mul_pow,← Finset.mul_sum,ripple]
  rw [mix_sum 2 m (fun x : ℝ => x^4) 1 0]
  simp
  ring

theorem weighted_odd {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    oddCost^5*4^4*u^3*v^2 ≤ (2/3*u+2*v)^5 := by
  rw [oddCost_pow]
  have hh : 0 ≤ (2*u-9*v)^2*(3*u^3+72*u^2*v+76*u*v^2+36*v^3) := by positivity
  linarith only [hh]

theorem weighted_even (u : ℝ) :
    evenCost^8*4*u^6 ≤ (1+u^2)^8 := by
  rw [evenCost_pow]
  have hh : 0 ≤ (5*u^2-3)^2*(3375*u^12+31050*u^10+130545*u^8+334476*u^6+
      590625*u^4+106250*u^2+9375) := by positivity
  linarith only [hh]

end SmallCaps.Grid

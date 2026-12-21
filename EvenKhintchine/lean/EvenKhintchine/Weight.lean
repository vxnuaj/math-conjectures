import EvenKhintchine.Bands
noncomputable section
namespace EK.Minor
open Real MeasureTheory Set
variable {p s : ℝ}

private def dom (p x : ℝ) := if x ≤ 1 then 1/3 else x^(1-p)

private theorem majorant (hp : 2 < p) :
    IntegrableOn (dom p) (Ioi 0) ∧ (∫ x in Ioi 0, dom p x) = 1/3+1/(p-2) := by
  have he : EqOn (dom p) (fun _ => 1/3) (Ioc 0 1) := fun x hx => if_pos hx.2
  have hf : EqOn (dom p) (fun x => x^(1-p)) (Ioi 1) := fun x hx => if_neg (not_le.mpr hx)
  have ht : 1-p < -1 := by linarith
  have h1 : IntegrableOn (dom p) (Ioc 0 1) := by
    rw [integrableOn_congr_fun he measurableSet_Ioc]
    exact integrableOn_const measure_Ioc_lt_top.ne
  have h2 : IntegrableOn (dom p) (Ioi 1) := by
    rw [integrableOn_congr_fun hf measurableSet_Ioi]
    exact integrableOn_Ioi_rpow_of_lt ht zero_lt_one
  rw [← Ioc_union_Ioi_eq_Ioi (show (0:ℝ) ≤ 1 by norm_num)]
  refine ⟨h1.union h2,?_⟩
  rw [setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi h1 h2,
    setIntegral_congr_fun measurableSet_Ioc he, setIntegral_congr_fun measurableSet_Ioi hf,
    integral_Ioi_rpow_of_lt ht zero_lt_one,setIntegral_const,Real.volume_real_Ioc,one_rpow,
    show 1-p+1 = -(p-2) by ring]
  norm_num; rw [show 2-p = -(p-2) by ring, div_neg,neg_div,neg_neg,one_div]

private theorem dominated (hq : p < 3) {x y : ℝ} (hx : 0 < x)
    (h2 : y ≤ x^2) (h4 : x ≤ 1 → y ≤ x^4/3) : wt p x * y ≤ dom p x := by
  have hwt : 0 ≤ wt p x := rpow_nonneg hx.le _
  unfold dom
  split_ifs with h
  · apply le_trans (mul_le_mul_of_nonneg_left (h4 h) hwt)
    unfold wt
    rw [← mul_div_assoc,← rpow_natCast x 4,← rpow_add hx]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    apply rpow_le_one hx.le h
    push_cast; linarith
  · apply le_trans (mul_le_mul_of_nonneg_left h2 hwt)
    unfold wt
    rw [← rpow_two,← rpow_add hx]
    exact le_of_eq (by ring_nf)

theorem constant_upper (hp : 2 < p) (hq : p < 3) : 2 * constant p ≤ 1/3 + 1/(p-2) := by
  obtain ⟨hi,he⟩ := majorant hp
  have hh : 2 * constant p ≤ 1/3+1/(p-2) := by
    unfold constant
    rw [← he, ← integral_const_mul]
    apply setIntegral_mono_on ((integrand_int hp hq).integrable.const_mul _) hi measurableSet_Ioi
    intro x hx
    change 0 < x at hx
    change 2 * (wt p x * remCos 1 x) ≤ dom p x
    rw [mul_left_comm]
    apply dominated hq hx
    · unfold remCos;rw [one_mul];linarith [cos_le_one x,sq_nonneg x]
    · intro ht
      have hc := Real.cos_bound (show |x| ≤ 1 by rwa [abs_of_pos hx])
      rw [abs_of_pos hx] at hc
      unfold remCos;rw [one_mul]
      linarith [(abs_le.mp hc).2,pow_nonneg hx.le 4]
  exact hh

theorem constant_bound (hp : 2 < p) (hq : p < 3) : constant p * (p-2) ≤ 2/3 := by
  have hh := constant_upper hp hq
  have he' : 1/(p-2)*(p-2) = 1 := div_mul_cancel₀ _ (by linarith)
  linarith [mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr hp.le)]

private theorem gauss_rem (hp : 2 < p) (hq : p < 3) :
    IntegrableOn (fun x => wt p x * (gauss x-1+x^2/2)) (Ioi 0) := by
  have hm : Measurable (fun x => wt p x * (gauss x-1+x^2/2)) := by unfold gauss wt; fun_prop
  apply (majorant hp).1.integrable.mono' hm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  change 0 < x at hx
  have h : 0 ≤ gauss x-1+x^2/2 := by unfold gauss;linarith [add_one_le_exp (-(x^2)/2)]
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (show 0 ≤ wt p x from rpow_nonneg hx.le _) h)]
  apply dominated hq hx
  · have h1 : gauss x ≤ 1 := exp_le_one_iff.mpr (by nlinarith)
    linarith [sq_nonneg x]
  · intro _
    have he : gauss x * (1+x^2/2) ≤ 1 := by
      unfold gauss
      rw [neg_div,exp_neg,inv_mul_le_iff₀ (exp_pos _)]
      linarith [add_one_le_exp (x^2/2)]
    linarith [mul_nonneg h (sq_nonneg x),pow_nonneg hx.le 4]

theorem normalize (hp : 2 < p) (hq : p < 3) {f : ℝ → ℝ} (hi : Integrable f (nu p)) :
    IntegrableOn (fun x => wt p x * f x) (Ioi 0) ∧
    (∫ x in Ioi 0, wt p x * f x) = constant p * ∫ x, f x ∂nu p := by
  have hc := constant_pos hp hq
  have hm : Measurable (density p) := by unfold density; fun_prop
  have hf : ∀ᵐ x ∂volume.restrict (Ioi (0:ℝ)), density p x < ⊤ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  unfold nu at *
  rw [integrable_withDensity_iff_integrable_smul₀' hm.aemeasurable hf] at hi
  rw [integral_withDensity_eq_integral_toReal_smul hm hf,← integral_const_mul]
  have he : (fun x => wt p x*f x) =ᵐ[volume.restrict (Ioi (0:ℝ))]
      fun x => constant p*((density p x).toReal • f x) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    change 0 < x at hx
    unfold wt density
    rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
    field_simp
  exact ⟨(hi.const_mul _).congr he.symm, integral_congr_ae he⟩

def phys (p s x : ℝ) := wt p x * (gauss x - wave s x ^ 2)

theorem phys_int (hp : 2 < p) (hq : p < 3) (hs : 1 ≤ s) :
    IntegrableOn (phys p s) (Ioi 0) := by
  apply Integrable.congr ((gauss_rem hp hq).integrable.sub
    (normalize hp hq (wave_int (scale_law hp hq) hs)).1.integrable)
  exact Filter.Eventually.of_forall fun x => by simp only [Pi.sub_apply,phys,waveRem];ring
end EK.Minor

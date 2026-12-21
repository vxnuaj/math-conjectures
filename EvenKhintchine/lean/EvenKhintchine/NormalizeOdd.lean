import EvenKhintchine.Weight

noncomputable section
namespace EK.Transition
open Real Filter Set MeasureTheory Topology
variable {p : ℝ}

theorem lower_integral (hp : 2 < p) (hq : p < 3) :
    (4:ℝ)^(2-p)/2 - (p-2)/16 ≤ (p-2)*constant p := by
  have ht : 1-p < -1 := by linarith
  have h4 : (0:ℝ) < 4 := by norm_num
  let f := fun x : ℝ => x^(1-p)/2 - 2*x^(-3:ℝ)
  have h1 := integrableOn_Ioi_rpow_of_lt ht h4
  have h2 := integrableOn_Ioi_rpow_of_lt (by norm_num : (-3:ℝ) < -1) h4
  have hi : IntegrableOn f (Ioi 4) volume := (h1.integrable.div_const 2).sub
    (h2.integrable.const_mul 2)
  have hh : (∫ x in Ioi 4, f x) ≤ constant p := by
    have hs := Ioi_subset_Ioi h4.le
    refine le_trans ?_ (setIntegral_mono_set (integrand_int hp hq) ?_
      (Eventually.of_forall fun _ h => hs h))
    · apply setIntegral_mono_on hi ((integrand_int hp hq).mono_set hs) measurableSet_Ioi
      intro x hx
      have hx' : 0 < x := h4.trans hx
      have h3 := rpow_le_rpow_of_exponent_le (show 1 ≤ x by change 4 < x at hx;linarith)
        (show -1-p ≤ -3 by linarith)
      unfold f integrand remCos
      rw [one_mul,show x^(1-p) = x^(-1-p)*x^2 by
        rw [← rpow_two,← rpow_add hx'];ring_nf]
      linarith only [h3,mul_le_mul_of_nonneg_left (neg_one_le_cos x)
        (rpow_nonneg hx'.le (-1-p))]
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      exact (mul_pos (rpow_pos_of_pos hx _) (rem_pos hx)).le
  unfold f at hh
  rw [integral_sub (h1.integrable.div_const _) (h2.integrable.const_mul _),
    integral_div,integral_const_mul,integral_Ioi_rpow_of_lt ht h4,
    integral_Ioi_rpow_of_lt (by norm_num : (-3:ℝ) < -1) h4,
    show 1-p+1=2-p by ring,show (-3:ℝ)+1 = -2 by norm_num,rpow_neg h4.le,rpow_two] at hh
  have hl := mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hp.le)
  have hne : 2-p ≠ 0 := by linarith
  convert! hl using 1
  field_simp
  ring

theorem normalized_range (hp : 2 < p) (hq : p < 3) :
    (p-2)*constant p ∈ Icc (1/16:ℝ) (2/3) := by
  have hh := rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ 4 by norm_num)
    (show -1 ≤ 2-p by linarith)
  rw [rpow_neg_one] at hh
  constructor <;> linarith [lower_integral hp hq,Minor.constant_bound hp hq]

theorem normalized_limit :
    Tendsto (fun p : ℝ => (p-2)*constant p) (𝓝[>] 2) (𝓝 (1/2)) := by
  have hl : Continuous (fun p : ℝ => (4:ℝ)^(2-p)/2-(p-2)/16) := by
    fun_prop (disch := norm_num)
  have hu : Continuous (fun p : ℝ => (1:ℝ)/2+(p-2)/6) := by fun_prop
  have he : ∀ᶠ p : ℝ in 𝓝[>] 2, 2 < p ∧ p < 3 := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (by norm_num : (2:ℝ) < 3))] with p hp hq using ⟨hp,hq⟩
  have ha := hl.continuousAt (x:=2) |>.continuousWithinAt (s:=Ioi 2)
  have hb := hu.continuousAt (x:=2) |>.continuousWithinAt (s:=Ioi 2)
  unfold ContinuousWithinAt at ha hb
  norm_num at ha hb
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ha hb (he.mono fun p h =>
    lower_integral h.1 h.2) ?_
  filter_upwards [he] with p h
  have hh := mul_le_mul_of_nonneg_left (Minor.constant_upper h.1 h.2) (sub_nonneg.mpr h.1.le)
  rw [mul_add,show (p-2)*(1/(p-2)) = 1 by field_simp [ne_of_gt (sub_pos.mpr h.1)]] at hh
  linarith

variable {m n : ℕ} {a : Fin m → ℝ} {b : Fin n → ℝ}

def differenceIntegrand (p : ℝ) (a : Fin m → ℝ) (b : Fin n → ℝ) (x : ℝ) :=
  Minor.wt p x * (cf a x - cf b x)

theorem signed_integral (ha : ∑ i, a i^2 = 1) (hb : ∑ i, b i^2 = 1)
    (hp : 2 < p) (hq : p < 3) :
    IntegrableOn (differenceIntegrand p a b) (Ioi 0) volume ∧
    (∫ x in Ioi 0, differenceIntegrand p a b x) = constant p * (moment a p - moment b p) := by
  obtain ⟨hi,he⟩ := kernel_identity (scale_law hp hq) a ha
  obtain ⟨hj,hf⟩ := kernel_identity (scale_law hp hq) b hb
  have hu : differenceIntegrand p a b =
      fun x => Minor.wt p x * ((EK.kernel a - EK.kernel b) x) := by
    ext x
    simp only [differenceIntegrand,Pi.sub_apply,EK.kernel]
    ring
  rw [hu,← he,← hf,← integral_sub hi hj]
  exact Minor.normalize hp hq (hi.sub hj)

theorem signed_endpoint (ha : ∑ i, a i^2 = 1) (hb : ∑ i, b i^2 = 1) :
    Tendsto (fun p => ∫ x in Ioi 0, differenceIntegrand p a b x)
      (𝓝[>] 2) (𝓝 ((entropy a - entropy b)/2)) := by
  have hd := ((deriv_moment a).sub (deriv_moment b)).tendsto_slope
  have hs : Ioi (2:ℝ) ⊆ ({2}ᶜ : Set ℝ) := fun _ hx => ne_of_gt hx
  have hh := normalized_limit.mul (hd.mono_left (nhdsWithin_mono _ hs))
  rw [show (1:ℝ)/2*(entropy a - entropy b) = (entropy a - entropy b)/2 by ring] at hh
  apply hh.congr'
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (by norm_num : (2:ℝ) < 3))] with p hp hq
  change 2 < p at hp
  rw [(signed_integral ha hb hp hq).2,slope_def_field]
  simp only [Pi.sub_apply,second,ha,hb,sub_self,sub_zero]
  field_simp [ne_of_gt (sub_pos.mpr hp)]

theorem dilated_signed (ha : ∑ i, a i^2 = 1) (hb : ∑ i, b i^2 = 1)
    (hp : 2 < p) (hq : p < 3) {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun x => Minor.wt p x * (cf a (s*x) - cf b (s*x))) (Ioi 0) volume ∧
    (∫ x in Ioi 0, Minor.wt p x * (cf a (s*x) - cf b (s*x))) =
      s^p * constant p * (moment a p - moment b p) := by
  obtain ⟨hi,he⟩ := signed_integral ha hb hp hq
  have h : (fun x => Minor.wt p x * (cf a (s*x) - cf b (s*x))) =ᵐ[volume.restrict (Ioi 0)]
      fun x => s*s^p*differenceIntegrand p a b (s*x) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    unfold differenceIntegrand Minor.wt
    change 0 < x at hx
    rw [mul_rpow hs.le hx.le, rpow_sub hs, rpow_neg_one]
    have := rpow_pos_of_pos hs p
    field_simp
  constructor
  · apply Integrable.congr _ h.symm
    apply Integrable.const_mul
    apply (integrableOn_Ioi_comp_mul_left_iff _ 0 hs).mpr
    simpa using hi
  rw [integral_congr_ae h,integral_const_mul,integral_comp_mul_left_Ioi _ 0 hs,
    mul_zero,smul_eq_mul,he]
  field_simp
end EK.Transition

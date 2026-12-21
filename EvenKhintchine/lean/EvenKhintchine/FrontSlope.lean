import EvenKhintchine.RayRate

noncomputable section
namespace EK.Transition
open Real Set Filter Topology MeasureTheory
variable {p x : ℝ}

def frontSlope := ∫ x in Ioi (0:ℝ), -log x * A0 x

theorem up_to_three : ∀ᶠ p in 𝓝[<] (3:ℝ), p ∈ Ico (2:ℝ) 3 := by
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (lt_mem_nhds (by norm_num : (2:ℝ)<3))] with p hp h using ⟨le_of_lt h,hp⟩

theorem frontSlope_int : IntegrableOn (fun x => -log x * A0 x) (Ioi (0:ℝ)) := by
  refine (major_int.integrable.const_mul 2).mono' (by unfold A0;fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  change 0 < x at hx
  have h := (width_le (p:=3) (by norm_num) hx).2
  rw [sub_self,rpow_zero,mul_one] at h
  rw [norm_eq_abs,abs_mul,abs_neg,← mul_assoc]
  exact mul_le_mul h (by simpa using A0_le x) (abs_nonneg _) (by unfold width;positivity)

theorem A_deriv : HasDerivWithinAt A frontSlope (Iio 3) 3 := by
  let f := fun p x : ℝ => x^(3-p)*A0 x
  let F := fun (p x : ℝ) => (f p x-f 3 x)/(p-3)
  have h : Tendsto (fun p => ∫ x in Ioi (0:ℝ), F p x) (𝓝[<] 3) (𝓝 frontSlope) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => 2*(width x*body x))
      (Eventually.of_forall fun p => by unfold F f A0;fun_prop) ?_
      (major_int.integrable.const_mul 2) ?_
    · filter_upwards [up_to_three] with p hp
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      change 0 < x at hx
      have h1 := width_diff (Ico_subset_Icc_self hp) (p:=p) (q:=3) (by norm_num) hx
      have h2 := mul_le_mul h1 (A0_le x) (abs_nonneg _) (by unfold width;positivity)
      have h3 := abs_pos.mpr (sub_ne_zero.mpr hp.2.ne)
      unfold F f
      rw [← sub_mul,norm_eq_abs,abs_div,abs_mul,div_le_iff₀ h3]
      linarith only [h2]
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    change 0 < x at hx
    have hd : HasDerivAt (fun p => f p x) (-log x*A0 x) 3 := by
      convert! (((hasDerivAt_id' (3:ℝ)).const_sub 3).const_rpow hx).mul_const (A0 x) using 1
      simp
    have hh := hd.tendsto_slope.mono_left (nhdsLT_le_nhdsNE _)
    apply hh.congr'
    exact Eventually.of_forall fun _ => slope_def_field ..
  rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)]
  apply h.congr'
  filter_upwards [up_to_three] with p hp
  rw [slope_def_field,A,front,front,← integral_sub (A0_int (Ico_subset_Icc_self hp))
    (A0_int (by norm_num)),← integral_div]

theorem firstGaussian {b : ℝ} (hb : 0 < b) :
    (∫ x : ℝ in Ioi 0, x * exp (-b*x^2)) = (2*b)⁻¹ := by
  have hd (x : ℝ) : HasDerivAt (fun x : ℝ => -(2*b)⁻¹ * exp (-b*x^2))
      (x * exp (-b*x^2)) x := by
    convert! ((hasDerivAt_pow 2 x).const_mul (-b)).exp.const_mul (-(2*b)⁻¹) using 1
    field
  have ht : Tendsto (fun y : ℝ => -(2*b)⁻¹ * exp (-b*y^2))
      atTop (𝓝 (-(2*b)⁻¹ * 0)) := Tendsto.const_mul _ (tendsto_exp_atBot.comp
      ((tendsto_pow_atTop two_ne_zero).const_mul_atTop_of_neg (neg_lt_zero.mpr hb)))
  convert! integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _ => hd x)
    (integrable_mul_exp_neg_mul_sq hb).integrableOn ht using 1
  simp

theorem A_two : A 2 = 1/12 := by
  have he : (fun x : ℝ => x^((3:ℝ)-2)*A0 x) = fun x : ℝ => x*exp (-(1/2)*x^2)/12 := by
    ext x;rw [show (3:ℝ)-2=1 by norm_num,rpow_one,A0];ring_nf
  unfold A front
  rw [he,integral_div,firstGaussian (by norm_num)]
  norm_num

theorem area_gt : 2 < area := by
  unfold area
  exact (lt_sqrt (by norm_num : (0:ℝ) ≤ 2)).mpr (by linarith [pi_gt_three])

theorem frontSlope_pos : 0 < frontSlope := by
  have h1 : A 2 < A 3 := by rw [A_two,A3];linarith [area_gt]
  apply (sub_pos.mpr h1).trans_le
  rw [A,front,front,← integral_sub (A0_int (by norm_num)) (A0_int (by norm_num))]
  refine integral_mono_ae ((A0_int (by norm_num)).integrable.sub
    (A0_int (by norm_num)).integrable) frontSlope_int ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  change 0 < x at hx
  simp only [sub_self,rpow_zero,show (3:ℝ)-2=1 by norm_num,rpow_one,← sub_mul]
  exact mul_le_mul_of_nonneg_right (by linarith [log_le_sub_one_of_pos hx]) (by unfold A0;positivity)

end EK.Transition

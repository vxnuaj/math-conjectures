import EvenKhintchine.Weight
import Mathlib.MeasureTheory.Integral.Prod
noncomputable section
namespace EK.Minor
open MeasureTheory Real Set Filter
variable {s p u b : ℝ}

private lemma layer (hs : 0 < s) (hb : 0 ≤ b) (hb' : b ≤ 1) :
    IntegrableOn (fun v => exp (-s*v)*flag v b) (Ioi 0) ∧
    (∫ v in Ioi 0, exp (-s*v)*flag v b) = (1-b^s)/s := by
  have hi := integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) 0
  have he (x : ℝ) : (∫ v in Ioi x, exp (-s*v)) = exp (-s*x)/s := by
    rw [integral_exp_mul_Ioi (neg_lt_zero.mpr hs)];ring
  rcases hb.eq_or_lt with h|h
  · subst b
    simp only [flag,if_pos (exp_pos _).le,mul_one,zero_rpow hs.ne',sub_zero,he,mul_zero,exp_zero]
    exact ⟨hi,trivial⟩
  have heq : (fun v => exp (-s*v)*flag v b) = (Iic (-log b)).indicator (fun v => exp (-s*v)) := by
    ext v
    simp [indicator,flag,← log_le_iff_le_exp h,show log b ≤ -v ↔ v ≤ -log b by constructor <;> intro <;> linarith]
  rw [heq]
  have hl := neg_nonneg.mpr (log_nonpos hb hb')
  refine ⟨hi.integrable.indicator measurableSet_Iic,?_⟩
  rw [setIntegral_indicator measurableSet_Iic,Ioi_inter_Iic,
    sub_div,eq_sub_iff_add_eq]
  have h1 := setIntegral_union (Ioc_disjoint_Ioi (le_refl (-log b))) measurableSet_Ioi
    (hi.mono_set Ioc_subset_Ioi_self) (hi.mono_set (Ioi_subset_Ioi hl))
  rw [Ioc_union_Ioi_eq_Ioi hl,he,he,mul_zero,exp_zero,
    show -s * -log b = log b*s by ring,← rpow_def_of_pos h] at h1
  exact h1.symm

private def flow (p s u v : ℝ) := K (delta p) s v * (wt p u * step v u)

private lemma flow_row (hs : 0 < s) (hu : 0 < u) :
    IntegrableOn (flow p s u) (Ioi 0) ∧
    (∫ v in Ioi 0, flow p s u v) = √s * phys p s (√s*u) := by
  obtain ⟨hi,he⟩ := layer hs (abs_nonneg _) (abs_cos_le_one u)
  obtain ⟨hj,hf⟩ := layer hs (show 0 ≤ gauss u from (exp_pos _).le)
    (exp_le_one_iff.mpr (by nlinarith))
  have hh : flow p s u = fun v => (s^(-delta p)*wt p u)*
      (exp (-s*v)*flag v |cos u| - exp (-s*v)*flag v (gauss u)) := by
    ext; unfold flow K step;ring
  rw [hh]
  refine ⟨(hi.integrable.sub hj).const_mul _,?_⟩
  rw [integral_const_mul,integral_sub hi hj,he,hf]
  have ht := sqrt_pos_of_pos hs
  have hg : gauss (√s*u) = gauss u ^ s := by
    unfold gauss
    rw [rpow_def_of_pos (exp_pos _), log_exp,mul_pow,sq_sqrt hs.le]
    congr 1;ring
  have hw : wave s (√s*u)^2 = |cos u|^s := by
    unfold wave
    rw [mul_div_cancel_left₀ _ ht.ne',← rpow_mul_natCast (abs_nonneg _),
      show s/2*(↑(2:ℕ):ℝ) = s by push_cast;ring]
  have hy : √s*wt p (√s*u) = s^(-delta p)*wt p u/s := by
    unfold wt delta
    rw [mul_rpow ht.le hu.le, ← mul_assoc,← rpow_one (√s),← rpow_mul ht.le,one_mul,
      ← rpow_add ht, sqrt_eq_rpow, ← rpow_mul hs.le]
    rw [mul_div_right_comm,← rpow_sub_one hs.ne']
    ring_nf
  rw [phys,hg,hw,← mul_assoc,hy]
  ring

private lemma abs_row (p : ℝ) (hs : 0 < s) (hu : 0 < u) :
    (∫ v in Ioi 0, ‖flow p s u v‖) = ‖∫ v in Ioi 0, flow p s u v‖ := by
  have hw (v) : 0 < K (delta p) s v := by unfold K;positivity
  have ht : 0 < wt p u := rpow_pos_of_pos hu _
  have hm (x y v : ℝ) (h : x ≤ y) : flag v y ≤ flag v x := by
    unfold flag;split_ifs <;> norm_num1
    all_goals linarith
  simp only [Real.norm_eq_abs]
  rcases le_total |cos u| (gauss u) with h|h
  · have hp (v) : 0 ≤ flow p s u v :=
      mul_nonneg (hw _).le (mul_nonneg ht.le (sub_nonneg.mpr (hm _ _ _ h)))
    simp only [abs_of_nonneg (hp _),abs_of_nonneg (integral_nonneg (f:=flow p s u) hp)]
  · have hn (v) : flow p s u v ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (hw _).le
        (mul_nonpos_of_nonneg_of_nonpos ht.le (sub_nonpos.mpr (hm _ _ _ h)))
    simp only [abs_of_nonpos (hn _),integral_neg,abs_of_nonpos (integral_nonpos hn)]

theorem layers (hp : 2 < p) (hq : p < 3) (hs : 1 ≤ s) :
    IntegrableOn (fun v => K (delta p) s v * Q p v) (Ioi 0) ∧
    F (delta p) (Q p) s = ∫ x in Ioi 0, phys p s x := by
  have hs' : 0 < s := by linarith
  have ht := sqrt_pos_of_pos hs'
  let μ := volume.restrict (Ioi (0:ℝ))
  have hm : Measurable (Function.uncurry (flow p s)) := by
    unfold flow K wt step gauss flag Function.uncurry
    refine Measurable.mul (by fun_prop) (Measurable.mul (by fun_prop) (Measurable.sub ?_ ?_))
    all_goals
      apply Measurable.ite _ measurable_const measurable_const
      apply measurableSet_le <;> fun_prop
  have he : (fun u => ∫ v in Ioi 0, flow p s u v) =ᵐ[μ] fun u => √s * phys p s (√s*u) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu using (flow_row hs' hu).2
  have hi : Integrable (Function.uncurry (flow p s)) (μ.prod μ) := by
    rw [integrable_prod_iff hm.aestronglyMeasurable]
    constructor
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu using (flow_row hs' hu).1
    · have hj : Integrable (fun u => phys p s (√s*u)) μ := by
        apply (integrableOn_Ioi_comp_mul_left_iff (phys p s) 0 ht).mpr
        simpa using phys_int hp hq hs
      apply ((hj.const_mul (√s)).norm).congr
      filter_upwards [ae_restrict_mem measurableSet_Ioi,he] with u hu he'
      change ‖√s * phys p s (√s * u)‖ = ∫ v in Ioi 0, ‖flow p s u v‖
      rw [abs_row p hs' hu,he']
  have hz (v : ℝ) : (∫ u in Ioi 0, flow p s u v) = K (delta p) s v * Q p v := integral_const_mul _ _
  constructor
  · simp_rw [← hz]
    exact hi.integral_prod_right
  · unfold F
    simp_rw [← hz]
    rw [← integral_integral_swap hi,integral_congr_ae he,integral_const_mul,
      integral_comp_mul_left_Ioi _ 0 ht,mul_zero,smul_eq_mul,mul_inv_cancel_left₀ ht.ne']
end EK.Minor

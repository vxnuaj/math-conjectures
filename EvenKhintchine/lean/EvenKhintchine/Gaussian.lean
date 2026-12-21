import EvenKhintchine.Coarse

noncomputable section
namespace EK.Transition
open Real Filter Topology MeasureTheory Set
variable {ι : Type*} {L : Filter ι} {f g : ι → ℝ} {m k : ℕ} {u v p : ℝ}

theorem negligible (h : ∀ᶠ i in L, |f i| ≤ g i) (hg : Tendsto g L (𝓝 0)) :
    Tendsto f L (𝓝 0) :=
  (tendsto_zero_iff_abs_tendsto_zero _).mpr
    (squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) h hg)

theorem negligible_mul {B : ℝ} (hf : Tendsto f L (𝓝 0))
    (hg : ∀ᶠ i in L, |g i| ≤ B) : Tendsto (fun i => f i*g i) L (𝓝 0) := by
  apply negligible (g:=fun i => |f i| * B)
  · filter_upwards [hg] with i hi
    rw [abs_mul];exact mul_le_mul_of_nonneg_left hi (abs_nonneg _)
  simpa using hf.abs.mul_const B

theorem by_error {a : ℝ} (hg : Tendsto g L (𝓝 a)) (hf : Tendsto (fun i => f i-g i) L (𝓝 0)) :
    Tendsto f L (𝓝 a) := by simpa using hf.add hg

theorem sq_scale (hm : 0 < m) (t : ℝ) : (m:ℝ)*(t/√m)^2=t^2 := by
  rw [div_pow,sq_sqrt (by positivity)];field_simp

theorem scale_top {n : ι → ℕ} (h : Tendsto n L atTop) :
    Tendsto (fun i => √(n i)) L atTop :=
  tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp h)

theorem in_window (hm : 0 < m) (ht : u ∈ window m) : |u / √m| ≤ π/2 := by
  have h := (lobe_mem (lobe_zoom hm 0 ht)).2
  simpa [zoom] using h

theorem cos_zoom (hm : 0 < m) (ht : u ∈ window m) :
    |cos (u / √m) ^ m| ≤ exp (-(u^2)/16) := by
  simpa only [sq_scale hm] using Pattern.cos_power_bound m (in_window hm ht)

theorem cos_to_gaussian (x : ℝ) :
    Tendsto (fun n : ℕ => cos (x/√n)^n) atTop (𝓝 (exp (-(x^2)/2))) := by
  have h : ∀ᶠ n : ℕ in atTop, |x / √n| ≤ 1 :=
    ((scale_top tendsto_id).const_div_atTop x).abs.eventually
      (ge_mem_nhds (by norm_num : |(0:ℝ)| < 1))
  have ht : Tendsto (fun n : ℕ => (n:ℝ)*log (cos (x/√n))) atTop (𝓝 (-(x^2)/2)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
      (tendsto_natCast_atTop_atTop.const_div_atTop (9*x^4))
    filter_upwards [h,eventually_gt_atTop 0] with n hn hn'
    have hh := mul_le_mul_of_nonneg_left (log_approx hn) (Nat.cast_nonneg (α:=ℝ) n)
    have he : (n:ℝ)* (9*(x/√n)^4) = 9*x^4/n := by
      rw [show (x/√n)^4=((x/√n)^2)^2 by ring,div_pow,sq_sqrt (by positivity)]
      field_simp
    rw [norm_eq_abs,show (n:ℝ)*log (cos (x/√n))- -(x^2)/2 =
        (n:ℝ)*(log (cos (x/√n))+(x/√n)^2/2) by linarith only [sq_scale hn' x],
      abs_mul,abs_of_nonneg (Nat.cast_nonneg _),← he]
    exact hh
  apply ht.rexp.congr'
  filter_upwards [h] with n hn
  rw [exp_nat_mul,exp_log (by linarith [cos_half hn])]

def J (m : ℕ) := ∫ t in window m, cos (t/√m)^m
def area := √(2*π)

theorem area_pos : 0 < area := by unfold area;positivity

theorem A3 : A 3 = area/24 := A_three

theorem J_limit : Tendsto J atTop (𝓝 area) := by
  let F (n : ℕ) := (window n).indicator (fun t : ℝ => cos (t/√n)^n)
  let G (t : ℝ) := exp (-(1/2)*t^2)
  have hJ (n) : J n = ∫ t, F n t := (integral_indicator measurableSet_Ioc).symm
  have hG : area = ∫ t, G t := by
    unfold G area
    rw [integral_gaussian,show π / (1/2) = 2*π by ring]
  rw [show J = _ from funext hJ,hG]
  refine tendsto_integral_filter_of_dominated_convergence _
    (Eventually.of_forall fun n => (Measurable.indicator (by fun_prop)
      (show MeasurableSet (window n) from measurableSet_Ioc)).aestronglyMeasurable) ?_
    (integrable_exp_neg_mul_sq (by norm_num : (0:ℝ)<1/16)) (Eventually.of_forall ?_)
  · filter_upwards [eventually_gt_atTop 0] with n hn
    refine Eventually.of_forall fun x => ?_
    rw [norm_eq_abs]
    unfold F
    by_cases hh : x ∈ window n
    · rw [indicator_of_mem hh,show -(1/16:ℝ)*x^2=-(x^2)/16 by ring]; exact cos_zoom hn hh
    · rw [indicator_of_notMem hh,abs_zero];exact (exp_pos _).le
  intro x
  rw [show G x = exp (-(x^2)/2) by unfold G; ring_nf]
  apply (cos_to_gaussian x).congr'
  filter_upwards [(scale_top tendsto_id).eventually (eventually_gt_atTop (2*|x|))] with n hn
  have ht : |x| < √n*π/2 := by
    change 2*|x| < √n at hn
    nlinarith [sqrt_nonneg (n:ℝ),pi_gt_three]
  exact (indicator_of_mem (show x ∈ window n from
    ⟨(abs_lt.mp ht).1,(abs_lt.mp ht).2.le⟩) (fun t => cos (t/√n)^n)).symm

theorem wt_space (hp : p ∈ Icc (2:ℝ) 3) (hu : 1 ≤ u) (hv : 1 ≤ v) :
    |Minor.wt p u - Minor.wt p v| ≤ 4 * |u-v| := by
  simp only [Minor.wt,← norm_eq_abs]
  refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (s:=Ici 1) (f':=fun x : ℝ => (-1-p)*x^(-1-p-1))
    (fun x hx => (hasDerivAt_rpow_const (Or.inl (by change 1 ≤ x at hx;linarith))).hasDerivWithinAt)
    ?_ (convex_Ici _) hv hu
  intro x hx
  rw [norm_eq_abs,abs_mul,abs_of_neg (by linarith [hp.1] : -1-p<0),
    abs_of_nonneg (rpow_nonneg (show 0 ≤ x by change 1 ≤ x at hx;linarith) _)]
  exact (mul_le_of_le_one_right (by linarith [hp.1])
    (rpow_le_one_of_one_le_of_nonpos hx (by linarith [hp.1]))).trans (by linarith [hp.2])
end EK.Transition

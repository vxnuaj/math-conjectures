import EvenKhintchine.Scaled

noncomputable section
namespace EK.Transition
open MeasureTheory Real Finset
variable {m l k : ℕ} {z : ℝ}

private theorem period_base (hm : m ≤ 9*l) (hl : 0 < l) (c : ℝ) :
    √m * (∫ u in c..c+π, |cos u|^l) ≤ 24 := by
  have hp : Function.Periodic (fun u => |cos u|^l) π := by
    intro x;simp [cos_add_pi]
  have hg := integrable_exp_neg_mul_sq (by positivity : 0 < (l:ℝ)/16)
  rw [hp.intervalIntegral_add_eq c (-π/2),show -π/2+π=π/2 by ring,
    intervalIntegral.integral_of_le (by linarith [pi_pos])]
  have h : (∫ u in Set.Ioc (-π/2) (π/2), |cos u|^l) ≤
      ∫ u : ℝ, exp (-((l:ℝ)/16)*u^2) := by
    refine le_trans ?_ (setIntegral_le_integral (s:=Set.Ioc (-π/2) (π/2)) hg
      (Filter.Eventually.of_forall fun _ => (exp_pos _).le))
    refine setIntegral_mono_on (Continuous.integrableOn_Icc (by fun_prop) |>.mono_set Set.Ioc_subset_Icc_self)
      hg.integrableOn measurableSet_Ioc ?_
    intro u hu
    have hh := Pattern.cos_power_bound l (show |u| ≤ π/2 by
      exact abs_le.mpr ⟨by linarith [hu.1],hu.2⟩)
    rwa [abs_pow,show -((l:ℝ)*u^2)/16 = -((l:ℝ)/16)*u^2 by ring] at hh
  refine (mul_le_mul_of_nonneg_left h (sqrt_nonneg _)).trans ?_
  rw [integral_gaussian,← sqrt_mul (by positivity),sqrt_le_iff]
  have hm' : (m:ℝ) ≤ 9*(l:ℝ) := by exact_mod_cast hm
  refine ⟨by norm_num,?_⟩
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_left pi_lt_four.le (Nat.cast_nonneg (α:=ℝ) m)]

theorem cell_power (hm : m ≤ 9*l) (hl : 0 < l) (hz : z ∈ Set.Icc (1/2:ℝ) 2) (k : ℕ) :
    cell m k (power l z) ≤ 96 := by
  have hz' : 0 < z := by linarith [hz.1]
  let c := z * edge k
  let f := fun u => |cos u|^l
  have hp : Function.Periodic f π := by intro x;unfold f;rw [cos_add_pi,abs_neg]
  have hc : Continuous f := by unfold f;fun_prop
  have h : (∫ u in c..z*edge (k+1), f u) ≤ ∫ u in c..(c+π)+π, f u := by
    apply intervalIntegral.integral_mono_interval le_rfl _
      (by rw [edge_add];unfold c;linarith [mul_le_mul_of_nonneg_right hz.2 pi_pos.le])
      (Filter.Eventually.of_forall fun u => by unfold f;positivity)
      (hc.intervalIntegrable ..)
    exact mul_le_mul_of_nonneg_left (edge_mono (Nat.le_succ k)) hz'.le
  rw [hp.intervalIntegral_add_eq_add c (c+π) (fun _ _ => hc.intervalIntegrable ..)] at h
  unfold cell lobe
  rw [← intervalIntegral.integral_of_le (edge_mono (Nat.le_succ _))]
  change √m * (∫ u in edge k..edge (k+1), f (z*u)) ≤ 96
  rw [intervalIntegral.integral_comp_mul_left f hz'.ne',smul_eq_mul,← div_eq_inv_mul,
    ← mul_div_assoc, div_le_iff₀ hz']
  have hh : √m * (∫ u in c..c+π,f u) ≤ 24 := period_base hm hl c
  exact (mul_le_mul_of_nonneg_left h (sqrt_nonneg _)).trans (by rw [mul_add];linarith [hz.1])

namespace Pattern
variable (a : Pattern m)

def good := univ.filter (fun i => |a.d i| ≤ 1/16)

theorem good_mem (i : Fin m) : i ∈ a.good ↔ |a.d i| ≤ 1/16 := by simp [good]

theorem good_z {i : Fin m} (hi : i ∈ a.good) : 1+a.d i ∈ Set.Icc (1/2:ℝ) 2 := by
  obtain ⟨h,h'⟩ := abs_le.mp ((a.good_mem i).mp hi)
  constructor <;> linarith

theorem omitted :
    ((m:ℝ) - ↑(#a.good)) ≤ 256*a.w ∧ |∑ i ∈ a.good, a.d i| ≤ 17*a.w := by
  let s := univ \ a.good
  have h (i) (hi : i ∈ s) : (1:ℝ)/16 ≤ |a.d i| := by
    exact le_of_not_ge fun h => (mem_sdiff.mp hi).2 ((a.good_mem i).mpr h)
  have h1 (i) (hi : i ∈ s) : 1 ≤ 256*a.d i^2 := by
    have hh := pow_le_pow_left₀ (by norm_num) (h i hi) 2
    rw [sq_abs] at hh
    linarith
  have h2 (i) (hi : i ∈ s) : |a.d i| ≤ 16*a.d i^2 := by
    nlinarith only [mul_le_mul_of_nonneg_right (h i hi) (abs_nonneg (a.d i)),sq_abs (a.d i)]
  have hm : (∑ i ∈ s,a.d i^2) ≤ a.w :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ s) (fun _ _ _ => sq_nonneg _)).trans a.w_d
  constructor
  · have hh := sum_le_sum h1
    rw [sum_const,nsmul_eq_mul,mul_one,← mul_sum] at hh
    have hs : (m:ℝ) = #s + (↑(#a.good) : ℝ) := by
      have he := card_sdiff_add_card_eq_card (subset_univ a.good)
      rw [card_univ,Fintype.card_fin] at he
      exact_mod_cast he.symm
    linarith only [hs,hh,hm]
  · have hh := (abs_sum_le_sum_abs _ s).trans (sum_le_sum h2)
    rw [← mul_sum] at hh
    have ht : (∑ i ∈ s, a.d i) + ∑ i ∈ a.good,a.d i = -(a.w)/2 :=
      (sum_sdiff (subset_univ _)).trans a.balance
    exact abs_le.mpr ⟨by linarith [(abs_le.mp hh).2,a.w_nn],by linarith [(abs_le.mp hh).1,a.w_nn]⟩

theorem many (h : 512*a.w + 8 ≤ (m:ℝ)) : m ≤ 2 * #a.good ∧ 8 ≤ m := by
  have hh : (m:ℝ) ≤ 2 * (#a.good:ℝ) := by linarith [a.omitted.1]
  exact ⟨by exact_mod_cast hh,by exact_mod_cast (show (8:ℝ) ≤ m by linarith [a.w_nn])⟩

theorem mean_bound (h : 0 < #a.good) (x : ℝ) :
    |a.P x| ≤ (↑(#a.good):ℝ)⁻¹ * ∑ i ∈ a.good, power (#a.good) (1+a.d i) x := by
  have hn : (0:ℝ) < #a.good := by exact_mod_cast h
  have hh := Real.geom_mean_le_arith_mean_weighted a.good (fun _ => (↑(#a.good):ℝ)⁻¹)
    (fun i => power (#a.good) (1+a.d i) x) (fun _ _ => by positivity)
    (by rw [sum_const,nsmul_eq_mul,mul_inv_cancel₀ hn.ne']) (fun _ _ => by unfold power;positivity)
  rw [← mul_sum] at hh
  rw [P,abs_mul,abs_prod]
  apply (mul_le_of_le_one_left (by positivity) (abs_cos_le_one _)).trans
  refine (prod_le_prod_of_subset_of_le_one (subset_univ a.good)
    (fun _ _ => abs_nonneg _) (fun _ _ _ => abs_cos_le_one _)).trans ?_
  refine le_trans (le_of_eq (prod_congr rfl ?_)) hh
  intro i _
  rw [power,← Real.rpow_natCast,← Real.rpow_mul (abs_nonneg _),mul_inv_cancel₀ hn.ne',rpow_one]

theorem mean_integral {μ : Measure ℝ} {g : ℝ → ℝ} (hg : ∀ᵐ x ∂μ, 0 ≤ g x)
    (h : 0 < #a.good) (hP : Integrable (fun x => g x * |a.P x|) μ)
    (hi : ∀ i ∈ a.good, Integrable (fun x => g x * power (#a.good) (1+a.d i) x) μ) :
    √m * (∫ x, g x * |a.P x| ∂μ) ≤ (↑(#a.good):ℝ)⁻¹ *
      ∑ i ∈ a.good, √m * (∫ x, g x * power (#a.good) (1+a.d i) x ∂μ) := by
  rw [← mul_sum,mul_left_comm _ (√m)]
  apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
  rw [← integral_finsetSum _ hi, ← integral_const_mul]
  refine integral_mono_ae hP ((integrable_finsetSum _ hi).const_mul _) ?_
  filter_upwards [hg] with x hx
  rw [← mul_sum,mul_left_comm _ (g x)]
  exact mul_le_mul_of_nonneg_left (a.mean_bound h x) hx

theorem P_cell (h : 512*a.w + 8 ≤ (m:ℝ)) (k : ℕ) :
    cell m k (fun x => |a.P x|) ≤ 96 := by
  obtain ⟨h1,h2⟩ := a.many h
  have hl : 0 < #a.good := by omega
  have hn : (0:ℝ) < #a.good := by exact_mod_cast hl
  have hi : IntegrableOn (fun x => |a.P x|) (Transition.lobe k) :=
    a.P_cont.abs.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hj (i) : IntegrableOn (power (#a.good) (1+a.d i)) (Transition.lobe k) :=
    (power_cont _ _).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hh := a.mean_integral (g:=fun _ => 1) (μ:=volume.restrict (Transition.lobe k))
    (Filter.Eventually.of_forall fun _ => zero_le_one) hl (by simpa using hi.integrable)
    (fun i _ => by simpa using (hj i).integrable)
  simp only [one_mul] at hh
  apply hh.trans
  rw [inv_mul_le_iff₀ hn]
  have hh' := sum_le_sum (s:=a.good) (fun i hi => cell_power (by omega : m ≤ 9 * #a.good)
    hl (a.good_z hi) k)
  rw [sum_const,nsmul_eq_mul] at hh'
  exact hh'
end Pattern
end EK.Transition

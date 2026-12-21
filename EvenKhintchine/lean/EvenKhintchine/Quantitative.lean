import EvenKhintchine.Resolvent
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

noncomputable section
namespace EK
open MeasureTheory Filter Set Real Topology
variable {ι : Type} [Fintype ι]

private theorem normalizer {r : ℝ} (hr : r ∈ Ioo 1 2) :
    (∫ t in Ioi (0:ℝ), rpowIntegrand₀₁ (r-1) t 1) ≤ 1/(r-1) + 1/(2-r) := by
  have hq : r-1 ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hi := integrableOn_rpowIntegrand₀₁_Ioi hq (show (0:ℝ) ≤ 1 by norm_num)
  have h1 := hi.mono_set (Ioc_subset_Ioi_self : Ioc (0:ℝ) 1 ⊆ Ioi 0)
  have h2 := hi.mono_set (Ioi_subset_Ioi (by norm_num : (0:ℝ) ≤ 1))
  have ha : -1 < r-2 := by linarith [hr.1]
  have hb : r-3 < -1 := by linarith [hr.2]
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0:ℝ) ≤ 1),
    setIntegral_union (t:=Ioi (1:ℝ)) (disjoint_left.mpr fun _ h k => (not_lt.mpr h.2) k) measurableSet_Ioi h1 h2]
  apply add_le_add
  · have hg : IntegrableOn (fun t : ℝ => t^(r-2)) (Ioc 0 1) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp (intervalIntegral.intervalIntegrable_rpow' ha)
    refine (setIntegral_mono_on h1 hg measurableSet_Ioc ?_).trans ?_
    · intro t ht
      rw [rpowIntegrand₀₁_eq_pow_div hq ht.1.le zero_le_one,show r-1-1 = r-2 by ring]
      have := ht.1
      rw [div_le_iff₀ (by positivity)]
      nlinarith [mul_nonneg (rpow_nonneg ht.1.le (r-2)) ht.1.le]
    · rw [← intervalIntegral.integral_of_le zero_le_one,integral_rpow (Or.inl ha),
        one_rpow,zero_rpow (by linarith),sub_zero,show r-2+1 = r-1 by ring]
  · refine (setIntegral_mono_on h2 (integrableOn_Ioi_rpow_of_lt hb zero_lt_one)
       measurableSet_Ioi ?_).trans ?_
    · intro t ht
      have ht' : 0 < t := zero_lt_one.trans ht
      rw [rpowIntegrand₀₁_eq_pow_div hq ht'.le zero_le_one,show r-1-1 = r-2 by ring,
        show r-3 = r-2-1 by ring,rpow_sub_one ht'.ne',mul_one]
      exact div_le_div_of_nonneg_left (by positivity) ht' (by linarith)
    · rw [integral_Ioi_rpow_of_lt hb zero_lt_one,one_rpow,show r-3+1 = -(2-r) by ring,neg_div_neg_eq]
theorem quantitative_stieltjes (c x : ι → ℝ) {r : ℝ} (hr : r ∈ Ioo 1 2)
    (hx : ∀ i, 0 ≤ x i) (hz : ∀ i, x i = 0 → c i = 0)
    {V : ℝ} (hv : 0 ≤ V)
    (hb : ∀ t : ℝ, 15 < t → V/2/t ≤ ∑ i, c i / (t + x i))
    (hs : ∀ t : ℝ, 0 < t → 0 ≤ ∑ i, c i / (t + x i)) :
    (r-1)*V/30 ≤ ∑ i, c i * (x i) ^ (r-2) := by
  have hq : r-1 ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hr.1], by linarith [hr.2]⟩
  let f := fun i t => c i / x i * rpowIntegrand₀₁ (r-1) t (x i)
  have hi (i) (_ : i ∈ Finset.univ) : Integrable (f i) (volume.restrict (Ioi 0)) :=
    (integrableOn_rpowIntegrand₀₁_Ioi hq (hx i)).integrable.const_mul _
  have he (t : ℝ) (ht : 0 < t) : (∑ i, f i t) = t^(r-2) * ∑ i, c i / (t+x i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold f
    rw [rpowIntegrand₀₁_eq_pow_div hq ht.le (hx i), show r-1-1 = r-2 by ring]
    rcases (hx i).eq_or_lt with h|h
    · simp [hz i h.symm]
    · field_simp
  have ha : r-3 < -1 := by linarith [hr.2]
  have h15 : (0:ℝ) < 15 := by norm_num
  have hi' : IntegrableOn (fun t => ∑ i, f i t) (Ioi 0) volume := integrable_finsetSum _ hi
  have hlow : V/2 * (∫ t in Ioi (15:ℝ), t^(r-3)) ≤ ∫ t in Ioi (0:ℝ), ∑ i, f i t := by
    rw [← integral_const_mul]
    have hh := Ioi_subset_Ioi h15.le
    refine le_trans ?_ (setIntegral_mono_set hi' ?_ (Eventually.of_forall fun _ h => hh h))
    · apply setIntegral_mono_on ((integrableOn_Ioi_rpow_of_lt ha h15).const_mul _)
        (hi'.mono_set hh) measurableSet_Ioi
      intro t ht
      have ht' : 0 < t := h15.trans ht
      rw [he _ ht',show r-3 = r-2-1 by ring,rpow_sub_one ht'.ne']
      convert! mul_le_mul_of_nonneg_left (hb t ht) (rpow_nonneg ht'.le (r-2)) using 1
      ring
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      change 0 ≤ ∑ i, f i t
      rw [he t ht]
      exact mul_nonneg (rpow_pos_of_pos ht _).le (hs t ht)
  have hnorm := normalizer hr
  have hpos : 0 < 2-r := by linarith [hr.2]
  have hp := hq.1
  apply le_of_mul_le_mul_right _ (integral_rpowIntegrand₀₁_one_pos hq)
  refine le_trans (mul_le_mul_of_nonneg_left hnorm (by positivity)) (le_trans ?_ (hlow.trans ?_))
  · rw [integral_Ioi_rpow_of_lt ha h15,show r-3+1 = r-2 by ring,
      show -(15:ℝ)^(r-2)/(r-2) = (15:ℝ)^(r-2)/(2-r) by rw [neg_div,← div_neg];ring_nf]
    have hh := rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 15)
      (show -1 ≤ r-2 by linarith)
    rw [rpow_neg_one] at hh
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left hh hv]
  rw [integral_finsetSum _ hi, Finset.sum_mul]
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro i _
  unfold f
  rw [integral_const_mul, integral_rpowIntegrand₀₁_eq_rpow_mul_const hq (hx i)]
  rcases (hx i).eq_or_lt with h|h
  · simp [hz i h.symm]
  · rw [show r-2 = r-1-1 by ring, rpow_sub_one (y:=r-1) h.ne']
    ring

private theorem grow {f : ℝ → ℝ} (hf : Continuous f)
    (h : ∀ z ∈ Ioo (0:ℝ) 1, ∃ v, HasDerivAt f v z ∧ 0 ≤ v) : MonotoneOn f (Icc 0 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc ..) hf.continuousOn
  · rw [interior_Icc]
    intro z hz
    obtain ⟨_,hd,_⟩ := h z hz
    exact hd.differentiableAt.differentiableWithinAt
  rw [interior_Icc]
  intro z hz
  obtain ⟨_,hd,hv⟩ := h z hz
  rwa [hd.deriv]
theorem quantitative_path (w x d : ι → ℝ) {r : ℝ} (hr : r ∈ Ioo 1 2)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ x i + d i)
    (h0 : ∑ i, w i * d i * (x i) ^ (r-1) = 0)
    {V : ℝ} (hv : 0 ≤ V)
    (hb : ∀ z ∈ Ioo (0:ℝ) 1, ∀ t : ℝ, 15 < t →
      V/2/t ≤ ∑ i, (w i * d i ^ 2) / (t + (x i + z * d i)))
    (hs : ∀ z ∈ Ioo (0:ℝ) 1, ∀ t : ℝ, 0 < t →
      0 ≤ ∑ i, (w i * d i ^ 2) / (t + (x i + z * d i))) :
    (∑ i, w i * (x i)^r) + r*(r-1)^2*V/60 ≤ ∑ i, w i * (x i + d i)^r := by
  have hr1 := hr.1
  have hr2 : 0 < r - 1 := by linarith
  let u := fun i z => x i + z * d i
  let f := fun z : ℝ => ∑ i, w i * (u i z)^r
  let g := fun z : ℝ => ∑ i, w i * d i * (u i z)^(r-1)
  have hpos (z : ℝ) (hz : z ∈ Ioo (0:ℝ) 1) (i) :
      0 < u i z ∨ d i = 0 ∧ x i = 0 := by
    have h1 := mul_nonneg (sub_nonneg.mpr hz.2.le) (hx i)
    have h2 := mul_nonneg hz.1.le (hy i)
    unfold u
    by_cases hh : 0 < x i
    · left; linarith [mul_pos (sub_pos.mpr hz.2) hh]
    by_cases hk : 0 < x i + d i
    · left; linarith [mul_pos hz.1 hk]
    exact Or.inr ⟨by linarith [hx i,hy i],by linarith [hx i]⟩
  have hd (b a : ℝ) (z : ℝ) (hz : z ∈ Ioo (0:ℝ) 1) (i) :
      HasDerivAt (fun y => b * (u i y)^a) (a * (b * d i * (u i z)^(a-1))) z := by
    rcases hpos z hz i with h|⟨h,k⟩
    · have hu : HasDerivAt (u i) (d i) z := by
        simpa [u] using ((hasDerivAt_id' z).mul_const (d i)).const_add (x i)
      convert! (hu.rpow_const (p:=a) (Or.inl h.ne')).const_mul b using 1
      ring
    · simp only [u,h,mul_zero,add_zero,zero_mul]
      exact hasDerivAt_const z _
  let b := (r-1)^2*V/30
  have hg : MonotoneOn (fun z => g z - z*b) (Icc 0 1) := by
    apply grow
    · unfold g u; fun_prop (disch := positivity)
    intro z hz
    have hg' : HasDerivAt g ((r-1) * ∑ i, w i * d i ^ 2 * (u i z)^(r-2)) z := by
      rw [Finset.mul_sum]
      apply HasDerivAt.fun_sum
      intro i _
      convert! hd (w i * d i) (r-1) z hz i using 1
      ring_nf
    refine ⟨_, hg'.sub ((hasDerivAt_id' z).mul_const b), ?_⟩
    rw [one_mul, sub_nonneg,show b = (r-1)*((r-1)*V/30) by unfold b; ring]
    apply mul_le_mul_of_nonneg_left _ hr2.le
    apply quantitative_stieltjes _ _ hr _ _ hv (hb z hz) (hs z hz)
    · intro i
      rcases hpos z hz i with h|⟨h,k⟩
      · exact h.le
      · simp [h,k]
    · intro i hi
      rcases hpos z hz i with h|⟨h,k⟩
      · exact (h.ne' hi).elim
      · simp [h]
  have hf : MonotoneOn (fun z => f z - z^2*(r*b/2)) (Icc 0 1) := by
    apply grow
    · unfold f u; fun_prop (disch := linarith)
    intro z hz
    have hf' : HasDerivAt f (r*g z) z := by
      unfold g
      rw [Finset.mul_sum]
      exact HasDerivAt.fun_sum fun i _ => hd (w i) r z hz i
    refine ⟨_,hf'.sub (((hasDerivAt_id' z).pow 2).mul_const (r*b/2)),?_⟩
    have hz0 : g 0 = 0 := by simpa [g,u] using h0
    have hh := hg (left_mem_Icc.mpr zero_le_one) (Ioo_subset_Icc_self hz) hz.1.le
    simp only [hz0,zero_mul,sub_zero] at hh
    norm_num
    linarith only [mul_nonneg (show 0 ≤ r by linarith) hh]
  have h := hf (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  simp [f,u,b] at h
  linarith only [h]
end EK

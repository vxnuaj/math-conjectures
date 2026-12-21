import SmallCaps.DimensionTilt
import SmallCaps.Inverse

noncomputable section
namespace SmallCaps.Tilt
open Real Finset Filter Topology
variable {n : ℕ} {a : Vec n} {t : ℝ}

/-! Relative convergence and its first-order term, for varying rows and levels. -/

theorem cumulant_lower (a : Vec n) (t : ℝ) :
    t^4 * fourth a ≤ (12 + 16/5*√(t^4 * fourth a))*deficit a t := by
  rw [deficit,mul_sum,fourth,mul_sum]
  apply sum_le_sum
  intro i _
  have hi : (t*a i)^2 ≤ √(∑ j, t^4 * a j^4) := by
    apply le_sqrt_of_sq_le
    rw [← pow_mul,show (2:ℕ)*2=4 by rfl,mul_pow]
    exact single_le_sum (f := fun j => t^4*a j^4) (by intros; positivity) (mem_univ i)
  have hh := loss_rational (t*a i)
  have hp := denom_pos (t*a i)
  have hn : 0 ≤ loss (t*a i) := le_trans (by positivity) hh
  rw [← mul_pow]
  apply ((div_le_iff₀ hp).mp hh).trans
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (by unfold denom; linarith only [hi]) hn

theorem cumulant_approximation (ha : normSq a = 1) (ht : 4 ≤ t)
    (htq : t^4 * fourth a ≤ 1) :
    |(1 - call a t/normalCall t)/(t^4 * fourth a) - 1/12| ≤
      √(t^4 * fourth a) + t^4 * fourth a + 61/t^2 := by
  set q := t^4 * fourth a
  set d := deficit a t
  have ht' : 0 < t := by linarith only [ht]
  have hq : 0 < q := mul_pos (by positivity) (fourth_pos ha)
  have hd : 0 < d := deficit_pos ha ht'
  have hdq : d ≤ q/12 := deficit_fourth a t
  have hd' : d ≤ 1 := by linarith only [hdq,htq]
  have hl : q ≤ (12+16/5*√q)*d := cumulant_lower a t
  have hs : q/12 - d ≤ √q*q := by
    linarith only [hl,mul_le_mul_of_nonneg_left hdq (sqrt_nonneg q),show 0 ≤ √q*q by positivity]
  have he : exp (-d) ≤ 1 := exp_le_one_iff.mpr (by linarith only [hd])
  have he₂ : exp (-d) ≤ 1-d+d^2 := by
    have hh := mul_le_mul_of_nonneg_right (add_one_le_exp d) (exp_pos (-d)).le
    rw [← exp_add,add_neg_cancel,exp_zero] at hh
    apply le_of_mul_le_mul_left _ (show 0 < d+1 by positivity)
    linarith only [hh,show 0 ≤ d^3 by positivity]
  have hc := normalCall_pos ht
  obtain ⟨hl',hu'⟩ := cumulant_bounds ha ht
  have h₁ : (1-(205+10*d)*d/t^2)*exp (-d) ≤ call a t/normalCall t :=
    (le_div_iff₀ hc).mpr hl'
  have h₂ : call a t/normalCall t ≤ (1+(205+520*d)*d/t^2)*exp (-d) :=
    (div_le_iff₀ hc).mpr hu'
  have herr (b : ℝ) (hb : 0 ≤ b) (hb' : b ≤ 725) :
      b*d/t^2 * exp (-d) ≤ 61/t^2*q := by
    apply (mul_le_of_le_one_right (by positivity) he).trans
    rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (sq_nonneg t)
    linarith only [hdq,hq,mul_le_mul_of_nonneg_right hb' hd.le]
  have e₁ := herr (205+10*d) (by positivity) (by linarith only [hd'])
  have e₂ := herr (205+520*d) (by positivity) (by linarith only [hd'])
  have hd₂ : d^2 ≤ q*q := by nlinarith only [hdq,hd,hq]
  rw [abs_le,le_sub_iff_add_le,sub_le_iff_le_add,le_div_iff₀ hq,div_le_iff₀ hq]
  constructor
  · linarith only [h₂,hs,he₂,e₂,hd₂]
  linarith only [h₁,add_one_le_exp (-d),e₁,hdq,show 0 ≤ √q*q by positivity,sq_nonneg q]

variable {ι : Type*} {F : Filter ι} {N : ι → ℕ} {A : (i : ι) → Vec (N i)} {T : ι → ℝ}

theorem call_asymptotic (ha : ∀ i, normSq (A i) = 1) (ht : Tendsto T F atTop)
    (hq : Tendsto (fun i => T i^4 * fourth (A i)) F (𝓝 0)) :
    Tendsto (fun i => (1 - call (A i) (T i)/normalCall (T i)) /
      (T i^4 * fourth (A i))) F (𝓝 (1/12)) := by
  have hu := (hq.sqrt.add hq).add ((tendsto_const_nhds (x := (61:ℝ))).div_atTop
    ((tendsto_pow_atTop (by decide : 2≠0)).comp ht))
  simp only [sqrt_zero,add_zero] at hu
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hu
  filter_upwards [ht.eventually (eventually_ge_atTop 4),hq.eventually_le_const zero_lt_one]
    with i hi hj
  rw [Real.norm_eq_abs]
  exact cumulant_approximation (ha i) hi hj

theorem relative_iff (ha : ∀ i, normSq (A i) = 1) (ht : ∀ᶠ i in F, 263/60 ≤ T i) :
    Tendsto (fun i => call (A i) (T i)/normalCall (T i)) F (𝓝 1) ↔
    Tendsto (fun i => T i^4 * fourth (A i)) F (𝓝 0) := by
  have hn (i : ι) : 0 ≤ T i^4 * fourth (A i) :=
    mul_nonneg (by positivity) (fourth_pos (ha i)).le
  constructor
  · intro h
    have hu := (h.const_sub 1).const_mul 16000
    simp only [sub_self,mul_zero] at hu
    apply squeeze_zero' (Eventually.of_forall hn) _ hu
    filter_upwards [ht,hu.eventually_lt_const zero_lt_one] with i hi hj
    have hs := (call_stability (ha i) hi).1
    rcases le_total 1 (T i^4 * fourth (A i)) with h'|h'
    · rw [min_eq_left h'] at hs
      linarith only [hs,hj]
    rw [min_eq_right h'] at hs
    linarith only [hs]
  intro h
  have hu := h.const_mul (7/6)
  simp only [mul_zero] at hu
  have hr : Tendsto (fun i => 1 - call (A i) (T i)/normalCall (T i)) F (𝓝 0) := by
    apply squeeze_zero' _ _ hu
    · filter_upwards [ht] with i hi
      exact le_trans (div_nonneg (le_min zero_le_one (hn i)) (by norm_num)) (call_stability (ha i) hi).1
    filter_upwards [ht] with i hi
    exact (call_stability (ha i) hi).2.trans
      (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num))
  simpa only [sub_sub_cancel,sub_zero] using hr.const_sub 1

end SmallCaps.Tilt

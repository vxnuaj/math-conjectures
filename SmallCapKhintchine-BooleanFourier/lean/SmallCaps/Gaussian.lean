import SmallCaps.Support

noncomputable section
namespace SmallCaps
open Real Filter Topology MeasureTheory Set

theorem φ_formula : φ = fun x => exp (-(1/2:ℝ)*x^2) / √(2*π) := by
  funext x
  unfold φ
  rw [show -(x^2)/2 = -(1/2:ℝ)*x^2 by ring]

theorem φ_integrable : Integrable φ := by
  rw [φ_formula]
  exact (integrable_exp_neg_mul_sq (by norm_num : (0:ℝ)<1/2)).div_const _

theorem φ_first : Integrable (fun x => x * φ x) := by
  simp only [φ_formula, ← mul_div_assoc]
  exact (integrable_mul_exp_neg_mul_sq (by norm_num : (0:ℝ)<1/2)).div_const _

theorem φ_mass : (∫ x, φ x) = 1 := by
  rw [φ_formula, integral_div, integral_gaussian, show π / (1/2) = 2*π by ring]
  exact div_self (by positivity)

theorem φ_centered : (∫ x, x * φ x) = 0 := by
  have e := integral_neg_eq_self (fun x => x * φ x) volume
  have he : ∀ x, φ (-x) = φ x := fun _ => by simp [φ]
  simp only [he, neg_mul, integral_neg] at e
  linarith

theorem φ_tail {a : ℝ} (ha : 0 ≤ a) :
    (∫ x in Ioi a, φ x) = (1 - response a)/2 := by
  have e := setIntegral_union (Ioc_disjoint_Ioi_same (a := (0:ℝ)) (b := a)) measurableSet_Ioi
    φ_integrable.integrableOn φ_integrable.integrableOn
  rw [Ioc_union_Ioi_eq_Ioi ha] at e
  have h : (∫ x in Ioi (0:ℝ), φ x) = 1/2 := by
    rw [φ_formula, integral_div, integral_gaussian_Ioi, show π / (1/2) = 2*π by ring]
    have hp : 0 < √(2*π) := by positivity
    field_simp
  rw [response,intervalIntegral.integral_of_le ha]
  linarith

theorem φ_first_tail (a : ℝ) : (∫ x in Ioi a, x * φ x) = φ a := by
  have hl : Tendsto φ atTop (𝓝 0) := by
    have h := tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_pow_atTop (show (2:ℕ) ≠ 0 by decide) (α := ℝ)).atTop_div_const
        (by norm_num : (0:ℝ)<2))
    unfold φ
    simpa only [Function.comp_def, φ, neg_div, zero_div] using
      (h.div_const (√(2*π)))
  have hd : ∀ x ∈ Ici a, HasDerivAt (fun z => -φ z) (x * φ x) x := by
    intro x _
    simpa only [neg_mul,neg_neg] using! (φ_deriv x).neg
  simpa using integral_Ioi_of_hasDerivAt_of_tendsto' hd
    φ_first.integrableOn (show Tendsto (fun z => -φ z) atTop (𝓝 0) by simpa using hl.neg)

theorem normal_abs {b r : ℝ} (hb : 0 ≤ b) (hr : 0 < r) :
    gaussian (fun z => |b-r*z|) = b*response (b/r) + r*(2*φ (b/r)) := by
  let F := fun z => b * φ z - r * (z * φ z)
  have hi : Integrable F := (φ_integrable.const_mul _).sub (φ_first.const_mul _)
  have hz : (∫ z, F z) = b := by
    unfold F
    rw [integral_sub (φ_integrable.const_mul _) (φ_first.const_mul _),integral_const_mul,
      integral_const_mul,φ_mass,φ_centered]
    ring
  have ht : (∫ z in Ioi (b/r), F z) = b*((1-response (b/r))/2)-r*φ (b/r) := by
    unfold F
    rw [integral_sub (φ_integrable.integrableOn.const_mul _) (φ_first.integrableOn.const_mul _),
      integral_const_mul,integral_const_mul,φ_tail (div_nonneg hb hr.le),φ_first_tail]
  have he : (fun z => |b-r*z| * φ z) = fun z => |F z| := by
    funext z
    unfold F
    rw [show b*φ z-r*(z*φ z)=(b-r*z)*φ z by ring,abs_mul,abs_of_pos (φ_pos _)]
  have h1 := integral_add_compl (measurableSet_Ioi (a := b/r)) hi
  have h2 := integral_add_compl (measurableSet_Ioi (a := b/r)) hi.abs
  rw [compl_Ioi] at h1 h2
  have hn : (∫ z in Ioi (b/r), |F z|) = -(∫ z in Ioi (b/r), F z) := by
    rw [← integral_neg]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro z h
    apply abs_of_nonpos
    have h' := (div_lt_iff₀ hr).mp (mem_Ioi.mp h)
    unfold F
    linarith only [mul_le_mul_of_nonneg_right h'.le (φ_pos z).le]
  have hp : (∫ z in Iic (b/r), |F z|) = ∫ z in Iic (b/r), F z := by
    apply setIntegral_congr_fun measurableSet_Iic
    intro z h
    apply abs_of_nonneg
    have h' := (le_div_iff₀ hr).mp (mem_Iic.mp h)
    unfold F
    linarith only [mul_le_mul_of_nonneg_right h' (φ_pos z).le]
  rw [gaussian,he]
  linarith only [hz,ht,h1,h2,hn,hp]


theorem normal_mix {b r : ℝ} (hb : 0 ≤ b) (hr : 0 < r) (w : ℝ) :
    gaussian (fun z => |b*w+r*z|) =
      b * (|w| * response (b/r*|w|)) + r*(2*φ (b/r*w)) := by
  have he : gaussian (fun z => |b*w+r*z|) = gaussian (fun z => |b*|w|-r*z|) := by
    rcases le_total 0 w with hw|hw
    · unfold gaussian
      rw [abs_of_nonneg hw, ← integral_neg_eq_self]
      simp [φ, sub_eq_add_neg]
    · rw [abs_of_nonpos hw]
      unfold gaussian
      simp only [mul_neg,sub_eq_add_neg, ← neg_add,abs_neg]
  rw [he,normal_abs (mul_nonneg hb (abs_nonneg _)) hr, mul_assoc, mul_div_right_comm]
  simp [φ,mul_pow]

theorem G_eval {m : ℕ} {b : ℝ} (hb : 0 ≤ b) (hr : 0 < √(1-m*b^2)) :
    let r := √(1-m*b^2)
    G m b = b * corr m (b/r) + r * R m (b/r) := by
  simp only [G, normal_mix hb hr, E_add,E_mul,corr,R]

end SmallCaps

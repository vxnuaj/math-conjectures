import SmallCaps.InverseWindow

noncomputable section
namespace SmallCaps.QI
open Real Finset Filter Topology MeasureTheory
variable {n k j m : ℕ} {x y z t a b r h s u v B c : ℝ} {o : Bool} {A d e w : Vec n} {p : Fin n → ℤ}

open SmallCaps.Tilt

def normal (B u t : ℝ) := env 2 ((t-u)/B)
def fee (B u t : ℝ) := B*bump ((t-u)/B)
def fees (B u v r t : ℝ) := fee B u t + fee B v t + fee B r t

theorem normal_pos (B u t : ℝ) : 0 < normal B u t := env_pos _ _
theorem fee_pos (hb : 0 < B) (u t : ℝ) : 0 < fee B u t := mul_pos hb (bump_pos _)
theorem fees_pos (hb : 0 < B) (u v r t : ℝ) : 0 < fees B u v r t :=
  add_pos (add_pos (fee_pos hb u t) (fee_pos hb v t)) (fee_pos hb r t)

theorem normal_int (hb : 0 < B) (u : ℝ) :
    Integrable (normal B u) ∧ (∫ t, normal B u t) = B*mass0 := by
  have he : normal B u = fun t => bell ((t+ -u)/B) := rfl
  rw [he]
  refine ⟨(bell_integrable.comp_div hb.ne').comp_add_right (-u),?_⟩
  rw [integral_add_right_eq_self (fun x => bell (x/B)),Measure.integral_comp_div bell,
    abs_of_pos hb,smul_eq_mul,bell_integral]

theorem fee_int (hb : 0 < B) (u : ℝ) :
    Integrable (fee B u) ∧ (∫ t, fee B u t) = π*B^2 := by
  have h : Integrable bump := by
    unfold bump
    simpa only [one_div] using (show Integrable (fun x : ℝ => (1+x^2)⁻¹) from integrable_inv_one_add_sq)
  have he : (∫ t, bump t) = π := by simpa only [bump,one_div] using cauchy_integral
  show Integrable (fun t => B*bump ((t+ -u)/B)) ∧
    (∫ t, B*bump ((t+ -u)/B)) = π*B^2
  refine ⟨((h.comp_div hb.ne').comp_add_right (-u)).const_mul B,?_⟩
  rw [integral_const_mul,integral_add_right_eq_self (fun x => bump (x/B)),
    Measure.integral_comp_div bump,abs_of_pos hb,smul_eq_mul,he]
  ring

theorem fees_int (hb : 0 < B) (u v r : ℝ) :
    Integrable (fees B u v r) ∧ (∫ t, fees B u v r t) ≤ 12*B^2 := by
  obtain ⟨i1,h1⟩ := fee_int hb u
  obtain ⟨i2,h2⟩ := fee_int hb v
  obtain ⟨i3,h3⟩ := fee_int hb r
  refine ⟨(i1.fun_add i2).add i3,?_⟩
  unfold fees
  rw [integral_add (i1.fun_add i2) i3,integral_add i1 i2,h1,h2,h3]
  linarith only [mul_le_mul_of_nonneg_right pi_lt_four.le (sq_nonneg B)]

theorem mass_lo : 2 ≤ mass0 := le_sqrt_of_sq_le (by linarith only [pi_gt_three])

theorem fee_zero (B t : ℝ) : fee B 0 t = B*bump (t/B) := by simp [fee]
theorem normal_zero (B t : ℝ) : normal B 0 t = env 2 (t/B) := by simp [normal]

theorem budget_upper {F : ℝ → ℝ} {q K : ℝ}
    (hf : Continuous F) (hb : 0 < B) (ha : 0 < a) (hq : 0 ≤ q) (hk : 0 ≤ K)
    (hw : ∀ t ∈ Set.Icc (-a) a, F t ≤ q*normal B s t + K*fees B u v r t) :
    (∫ t in -a..a, F t) ≤ q*(B*mass0)+K*(12*B^2) := by
  obtain ⟨h1,e1⟩ := normal_int hb s
  obtain ⟨h2,e2⟩ := fees_int hb u v r
  have hi := (h1.const_mul q).fun_add (h2.const_mul K)
  apply (intervalIntegral.integral_mono_on (neg_le_self ha.le)
    (hf.intervalIntegrable _ _) hi.intervalIntegrable hw).trans
  apply le_trans (full_bound (neg_le_self ha.le) hi (fun t =>
    add_nonneg (mul_nonneg hq (normal_pos _ _ _).le)
      (mul_nonneg hk (fees_pos hb _ _ _ _).le)))
  rw [integral_add (h1.const_mul _) (h2.const_mul _),integral_const_mul,integral_const_mul,e1]
  exact add_le_add_right (mul_le_mul_of_nonneg_left e2 hk) _

theorem budget_lower {F : ℝ → ℝ} {K : ℝ}
    (hf : Continuous F) (hb : 0 < B) (ha : 0 < a) (hk : 0 ≤ K)
    (hw : ∀ t ∈ Set.Icc (-a) a, normal B 0 t ≤ F t + K*fees B u v r t)
    (ho : ∀ t, a ≤ |t| → normal B 0 t ≤ K*fees B u v r t) :
    B*mass0 ≤ (∫ t in -a..a, F t) + K*(12*B^2) := by
  obtain ⟨h1,e1⟩ := normal_int hb 0
  obtain ⟨h2,e2⟩ := fees_int hb u v r
  have hi := (hf.integrableOn_Icc (μ := volume) (a := -a) (b := a)).integrable_indicator measurableSet_Icc
  have he := integral_mono h1 (hi.fun_add (h2.const_mul K)) (by
    intro t
    dsimp only
    by_cases ht : t ∈ Set.Icc (-a) a
    · rw [Set.indicator_of_mem ht]
      exact hw t ht
    rw [Set.indicator_of_notMem ht,zero_add]
    exact ho t (le_of_not_ge (fun h => ht (abs_le.mp h))))
  rw [e1,integral_add hi (h2.const_mul K),integral_indicator measurableSet_Icc,
    integral_const_mul] at he
  rw [intervalIntegral.integral_of_le (neg_le_self ha.le),← integral_Icc_eq_integral_Ioc]
  exact he.trans (add_le_add_right (mul_le_mul_of_nonneg_left e2 hk) _)

end SmallCaps.QI


import SmallCaps.Stop
import Mathlib.Probability.CentralLimitTheorem

noncomputable section
namespace SmallCaps
open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal

def fair (n : ℕ) : Measure (Cube n) := ((2:ℝ≥0∞)^n)⁻¹ • Measure.count

instance fair_prob (n : ℕ) : IsProbabilityMeasure (fair n) where
  measure_univ := by
    rw [fair,Measure.smul_apply,Measure.count_apply_finite _ (Set.finite_univ)]
    simp [Cube,ENNReal.inv_mul_cancel]

theorem fair_E {n : ℕ} (f : Cube n → ℝ) : (∫ x, f x ∂fair n) = E f := by
  rw [fair, integral_smul_measure,integral_count,E]
  simp [div_eq_mul_inv,mul_comm]

theorem phase {n : ℕ} (s : Finset (Fin n)) (v : ℂ) :
    (∑ x : Cube n, Complex.exp (v * (∑ i ∈ s, (X x i : ℂ)))) =
      2^n * ((Complex.exp v + Complex.exp (-v))/2)^s.card := by
  induction s using Finset.induction_on with
  | empty => simp [Cube]
  | @insert i s hi ih =>
    let P := fun x : Cube n => Complex.exp (v * (∑ j ∈ insert i s, (X x j : ℂ)))
    have h : ∀ x, P x + P (flip i x) =
        (Complex.exp v + Complex.exp (-v)) *
          Complex.exp (v * (∑ j ∈ s, (X x j : ℂ))) := by
      intro x
      have e : (∑ j ∈ s, (X (flip i x) j : ℂ)) = ∑ j ∈ s, (X x j : ℂ) := by
        apply sum_congr rfl
        intro j hj
        have hn : j ≠ i := by rintro rfl; contradiction
        simp [X,flip,hn]
      unfold P
      rw [sum_insert hi,sum_insert hi,e,X_flip,Complex.ofReal_neg,mul_add,mul_add,
        Complex.exp_add,Complex.exp_add,add_mul]
      cases hx : x i <;> simp [X,hx, add_comm]
    have hf := sum_congr (s₁ := univ) rfl (fun i _ => h i)
    rw [sum_add_distrib,Equiv.sum_comp,← mul_sum,ih] at hf
    rw [card_insert_of_notMem hi,pow_succ _ s.card]
    change (∑ x, P x) = _
    linear_combination (norm := ring) hf / 2

def Y (n : ℕ) (x : Cube n) := (Real.sqrt n)⁻¹ * walk x
def law (n : ℕ) : ProbabilityMeasure ℝ :=
  ⟨(fair n).map (Y n), Measure.isProbabilityMeasure_map (measurable_of_finite _).aemeasurable⟩

theorem char_walk (n : ℕ) (t : ℝ) :
    charFun (law n : Measure ℝ) t =
      ((Complex.exp (((Real.sqrt n)⁻¹ * t : ℝ) * (Complex.I : ℂ)) +
       Complex.exp (-(((Real.sqrt n)⁻¹ * t : ℝ) * (Complex.I : ℂ))))/2)^n := by
  rw [charFun_apply_real]
  change (∫ x : ℝ, _ ∂(fair n).map (Y n)) = _
  rw [integral_map_of_stronglyMeasurable (measurable_of_finite _)
    (by fun_prop),fair,integral_smul_measure,integral_count]
  let v := (((Real.sqrt n)⁻¹ * t : ℝ) * (Complex.I : ℂ))
  have he : ∀ x, (t:ℂ) * Y n x * Complex.I = v * (∑ i, (X x i : ℂ)) := by
    intro x
    unfold Y v walk
    push_cast
    ring
  simp only [he,phase,card_univ,Fintype.card_fin]
  change _ = ((Complex.exp v + Complex.exp (-v))/2)^n
  simp [Complex.real_smul]

theorem clt : Tendsto law atTop (𝓝 (⟨gaussianReal 0 1,inferInstance⟩ : ProbabilityMeasure ℝ)) := by
  apply ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr
  intro t
  let f : Cube 1 → ℝ := fun x => X x 0
  have h₀ : (∫ x, f x ∂fair 1) = 0 := by
    rw [fair_E]
    rw [show f = lin (fun _ : Fin 1 => 1) by funext x; simp [lin,f],centered]
  have h₁ : (∫ x, (f^2) x ∂fair 1) = 1 := by
    rw [fair_E]
    have he : ∀ x, (f^2) x = 1 := by intro x; simp [f,X]
    rw [show f^2 = fun _ => (1:ℝ) from funext he, E_const]
  have h := tendsto_charFun_inv_sqrt_mul_pow (measurable_of_finite f).aemeasurable h₀ h₁ t
  have e : f = Y 1 := by ext x; simp [Y,walk,f]
  rw [e] at h
  change Tendsto (fun n : ℕ => charFun (law 1 : Measure ℝ) ((Real.sqrt n)⁻¹*t)^n) _ _ at h
  change Tendsto _ _ (𝓝 (charFun (gaussianReal 0 1) t))
  simpa only [char_walk,charFun_gaussianReal,Nat.cast_one,Real.sqrt_one,inv_one,one_mul,
    pow_one,Complex.ofReal_zero,mul_zero,zero_mul,zero_sub,NNReal.coe_one,
    Complex.ofReal_one,neg_div] using h
end SmallCaps

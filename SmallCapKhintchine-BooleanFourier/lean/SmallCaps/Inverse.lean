import SmallCaps.Effective

/-! The two quantitative inverse estimates and their implication for cap localization.
InverseTheorem discharges this specification through a parity-matched Fourier argument. -/
noncomputable section
namespace SmallCaps
open Finset Real
variable {n : ℕ}

def phaseErrorSq (a : Vec n) (r : ℝ) (p : Fin n → ℤ) :=
  (∑ i, (|a i| - r*p i)^2) / r^2

/-- true means odd, the upper endpoint. At the even endpoint the residual
enters linearly because the integer sum has an atom at zero. -/
def phaseCost (odd : Bool) (a : Vec n) (r : ℝ) (p : Fin n → ℤ) :=
  |fourth a / r^2 - 1| +
    if odd then phaseErrorSq a r p else √(phaseErrorSq a r p)

def phaseParity (odd : Bool) (p : Fin n → ℤ) :=
  if odd then Odd (∑ i, p i) else Even (∑ i, p i)

def endpointGap (odd : Bool) (a : Vec n) :=
  1 + (if odd then (-1:ℝ) else 1) * (normalizedError (moment a) / fourth a)

def QuantitativeInverse : Prop :=
  ∃ C τ : ℝ, 1 ≤ C ∧ 0 < τ ∧
    ∀ {n : ℕ} (a : Vec n), normSq a = 1 → fourth a ≤ τ → ∀ odd : Bool,
    (∃ r : ℝ, 0 < r ∧ ∃ p : Fin n → ℤ, phaseParity odd p ∧
      phaseCost odd a r p ≤ C*(endpointGap odd a + C*√(fourth a))) ∧
    (∀ r : ℝ, 0 < r → ∀ p : Fin n → ℤ, phaseParity odd p →
      endpointGap odd a ≤ C*(phaseCost odd a r p + √(fourth a)))

theorem fourth_pos {a : Vec n} (ha : normSq a = 1) : 0 < fourth a := by
  have he : ∃ i, a i ≠ 0 := by
    by_contra! h
    simp [normSq,h] at ha
  obtain ⟨i,hi⟩ := he
  exact (show 0 < a i ^ 4 by positivity).trans_le
    (single_le_sum (f := fun j => a j ^ 4) (fun _ _ => by positivity) (mem_univ i))

theorem endpoint_of_quantitative (h : QuantitativeInverse) : PositiveEndpoint := by
  obtain ⟨C,τ,hC,hτ,hq⟩ := h
  have hc : 0 < C := by linarith
  intro ε he
  let δ := min τ (min (ε/(2*C)) ((ε/(2*C^2))^2))
  have hd : 0 < δ := by unfold δ; positivity
  refine ⟨δ,hd,?_⟩
  intro n a ha hsmall
  have hp := fourth_pos ha
  have hτ' : δ ≤ τ := min_le_left _ _
  have hd₁ : δ ≤ ε/(2*C) := (min_le_right _ _).trans (min_le_left _ _)
  have hd₂ : δ ≤ (ε/(2*C^2))^2 := (min_le_right _ _).trans (min_le_right _ _)
  have h1 := (le_div_iff₀ (by positivity : 0 < 2*C)).mp hd₁
  have hs : √(fourth a) ≤ ε/(2*C^2) :=
    (sqrt_le_iff.mpr ⟨by positivity,hsmall.trans hd₂⟩)
  have h2 := (le_div_iff₀ (by positivity : 0 < 2*C^2)).mp hs
  obtain ⟨r,hr,p,hpar,hcost⟩ := (hq a ha (hsmall.trans hτ') true).1
  simp only [phaseCost,endpointGap,phaseParity,if_true] at hcost hpar
  have hsq : 0 ≤ phaseErrorSq a r p := by unfold phaseErrorSq; positivity
  have h3 : 0 ≤ 1 - normalizedError (moment a)/fourth a + C*√(fourth a) := by
    apply nonneg_of_mul_nonneg_right _ hc
    linarith only [hcost,hsq,abs_nonneg (fourth a / r^2 - 1)]
  constructor
  · apply (div_le_iff₀ hp).mp
    linarith only [h3,h2,he,mul_le_mul_of_nonneg_right hC
      (show 0 ≤ C*√(fourth a) by positivity)]
  intro hl
  have hl' := (le_div_iff₀ hp).mpr hl
  have h4 : |fourth a / r^2 - 1| + phaseErrorSq a r p ≤ ε := by
    linarith only [h1,h2,hcost,mul_le_mul_of_nonneg_left hl' hc.le]
  refine ⟨r,hr,?_,p,hpar,?_⟩
  · apply (div_le_iff₀ (sq_pos_of_pos hr)).mp
    linarith only [h4,hsq,le_abs_self (fourth a / r^2 - 1)]
  apply (div_le_iff₀ (sq_pos_of_pos hr)).mp
  change phaseErrorSq a r p ≤ _
  linarith only [h4,abs_nonneg (fourth a / r^2 - 1)]

end SmallCaps

import SmallCaps.InverseBackward

noncomputable section
namespace SmallCaps
open Real Finset

/-- Uniform inverse theorem with a common explicit (nonoptimized) constant. -/
theorem quantitative_inverse_explicit {n : ℕ} (a : Vec n) (ha : normSq a = 1)
    (hu : fourth a ≤ 1/10000) (o : Bool) :
    let C : ℝ := 500000000000000
    (∃ r : ℝ, 0 < r ∧ ∃ p : Fin n → ℤ, phaseParity o p ∧
      phaseCost o a r p ≤ C*(endpointGap o a + C*√(fourth a))) ∧
    (∀ r : ℝ, 0 < r → ∀ p : Fin n → ℤ, phaseParity o p →
      endpointGap o a ≤ C*(phaseCost o a r p + √(fourth a))) :=
  ⟨QI.forward le_rfl ha hu o,fun _ hr _ hp => QI.backward le_rfl ha hu hr hp⟩

theorem quantitative_inverse : QuantitativeInverse :=
  ⟨500000000000000,1/10000,by norm_num,by norm_num,
    fun _ ha hu o => quantitative_inverse_explicit _ ha hu o⟩

theorem positive_endpoint : PositiveEndpoint := endpoint_of_quantitative quantitative_inverse

end SmallCaps


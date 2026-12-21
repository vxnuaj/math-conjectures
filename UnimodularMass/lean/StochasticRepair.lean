import RepairSupport
noncomputable section
open Finset Real
namespace Mass.Repair
variable {J I : Type} [Fintype J] [Fintype I]
variable {Ω : Type} {B : Finset Ω} {p : Ω → ℝ} {t : I → ℝ} {A Z : Ω → Board J I}
  {x y : Ω} {U V : Board J I}

/-- Original stochastic-matrix formulation. Index j denotes a slot and i denotes a label. -/
theorem stochastic (nn : ∀ x ∈ B, 0 ≤ p x) (norm : ∑ x ∈ B, p x = 1)
    (nonneg : ∀ x ∈ B, p x ≠ 0 → ∀ j i, 0 ≤ A x j i)
    (one : ∀ x ∈ B, p x ≠ 0 → ∀ j, ∑ i, A x j i = 1)
    (small : error B p (goal B p A) A ≤ 2*(Fintype.card I:ℝ)) :
    ∃ Z : Ω → Board J I, (∀ x j i, 0 ≤ Z x j i) ∧ (∀ x j, ∑ i, Z x j i = 1) ∧
      mean B p Z = mean B p A ∧ (∀ x i, row (Z x) i = goal B p A i) ∧
      cost B p A Z ≤ 4*(Fintype.card I:ℝ)^3 := by
  have box (x) (hx : x ∈ B) (n : p x ≠ 0) : A x ∈ Set.Icc 0 1 :=
    ⟨nonneg x hx n,fun j i => (single_le_sum (fun a _ => nonneg x hx n j a) (mem_univ i)).trans
      (one x hx n j).le⟩
  obtain ⟨Z,hz,c,m,r,d⟩ := repair (d := fun _ => 1) nn norm box one
  refine ⟨Z,hz.1,c,m,r,d.trans ?_⟩
  have e : 0 ≤ error B p (goal B p A) A := sum_nonneg fun x hx =>
    mul_nonneg (nn x hx) (sum_nonneg fun _ _ => abs_nonneg _)
  have a : scale I ≤ 2*(Fintype.card I:ℝ) := by unfold scale; linarith
  have sq : (Fintype.card I:ℝ)^2 ≤ (Fintype.card I:ℝ)^3 := by
    by_cases h : Fintype.card I = 0
    · simp [h]
    apply pow_le_pow_right₀ _ (by decide)
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
  exact (mul_le_mul a small e (by positivity)).trans (by nlinarith only [sq])
end Mass.Repair

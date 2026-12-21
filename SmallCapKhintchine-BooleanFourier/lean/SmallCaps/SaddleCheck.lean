import SmallCaps.SaddleBudget
import Mathlib.Tactic.FinCases

noncomputable section
namespace SmallCaps.Tilt

/-! Exact certificates for the two rows printed in the scalar wave argument.
The coefficients in this basis are partial sums in the monomial basis.
The bound used in the proof is also checked directly in credit_polynomials. -/

def creditBasis (a : Fin 11 → ℝ) (y : ℝ) :=
  a 0*(1-y) + a 1*(y-y^2) + a 2*(y^2-y^3) + a 3*(y^3-y^4) +
  a 4*(y^4-y^5) + a 5*(y^5-y^6) + a 6*(y^6-y^7) + a 7*(y^7-y^8) +
  a 8*(y^8-y^9) + a 9*(y^9-y^10) + a 10*y^10

set_option maxHeartbeats 1600000 in
theorem credit_table_low :
    ∃ a : Fin 11 → ℝ, (∀ y : ℝ, credit y y = creditBasis a y) ∧
      ∀ i : Fin 11, ⌊a i / 100000⌋ =
        ![0,2362,7552,10649,9500,7122,5330,5111,5077,5074,5074] i := by
  refine ⟨![0, 5434776000/23, 17370142200/23,
      1064932950, 174806843445/184, 1572552319051/2208,
      29422205999069/55200, 141072287627089/276000, 140138402772817/276000,
      700271077708949/1380000, 152229238796543/300000],?_,?_⟩
  · intro y
    simp [creditBasis,credit,amount]
    ring
  intro i
  fin_cases i <;> norm_num [Int.floor_eq_iff]

set_option maxHeartbeats 1600000 in
theorem credit_table_high :
    ∃ a : Fin 11 → ℝ, (∀ y : ℝ, credit (1+2/3*y) 1 = creditBasis a y) ∧
      ∀ i : Fin 11, ⌊a i / 100000⌋ =
        ![5074,17191,20518,15209,10534,8848,8522,8486,8484,8484,8484] i := by
  refine ⟨![152229238796543/300000, 35586451872238957/20700000, 127420834022018671/62100000,
      283350054013644893/186300000, 588775959136913639/558900000, 1483555687186348373/1676700000,
      1429004994517973333/1676700000, 4268947289265023999/5030100000, 4267638287923031039/5030100000,
      4267582657359129599/5030100000, 1365626115003875/1609632],?_,?_⟩
  · intro y
    simp [creditBasis,credit,amount]
    ring
  intro i
  fin_cases i <;> norm_num [Int.floor_eq_iff]

end SmallCaps.Tilt

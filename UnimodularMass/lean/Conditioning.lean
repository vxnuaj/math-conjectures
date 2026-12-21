import ThreePointLaw
import CrossLaw
import Mathlib.Tactic.FinCases
noncomputable section
open Finset Matrix Real
open scoped Matrix
namespace Mass.Examples.Bits
open Three
def P : Fin 2 → Law :=
  ![(bit (t := 1/3) (by norm_num) (by norm_num)).law,
    (bit (t := 2/3) (by norm_num) (by norm_num)).law]
def A : Mat 1 2 := !![1,1]
def a : Vec 2 := ![1,0]
def b : Vec 2 := ![0,1]

theorem atoms : joint P a = 1/9 ∧ joint P b = 4/9 ∧
    (∀ x, A *ᵥ x = 1 → x ≠ a → x ≠ b → joint P x = 0) := by
  refine ⟨?_,?_,?_⟩
  · norm_num [joint,Fin.prod_univ_two,P,a,bit,Three.law,Three.atom]
  · norm_num [joint,Fin.prod_univ_two,P,b,bit,Three.law,Three.atom]
  intro x e u v
  by_contra nz
  have g := Discrete.jointSupport x nz 0
  have within (i : Fin 2) (s : 0 < (P i).p (x i)) : x i = 0 ∨ x i = 1 := by
    by_contra! h
    fin_cases i <;> simp [P,Three.law,bit,Three.atom] at s <;>
      split_ifs at s <;> simp_all
  have eq := congrFun e 0
  norm_num [A,mulVec,dotProduct,Fin.sum_univ_two] at eq
  rcases within 0 g with t|t
  · apply v
    ext j
    fin_cases j <;> simp [b] <;> omega
  apply u
  ext j
  fin_cases j <;> simp [a] <;> omega

theorem condition :
    (P 0).mean = 1/3 ∧ (P 1).mean = 2/3 ∧ Central A P 1 ∧
    mass A P 1 = 5/9 ∧
    HasSum (fun x : Vec 2 => if A *ᵥ x = 1 then (x 0:ℝ) * joint P x / mass A P 1 else 0)
      (1/5) := by
  have e : mass A P 1 = 5/9 := by
    change (∑' x, if A *ᵥ x = 1 then joint P x else 0) = _
    rw [tsum_eq_sum (s := {a,b}),sum_insert (by decide : a ∉ ({b} : Finset (Vec 2))),sum_singleton,
      if_pos (show A *ᵥ a = 1 by rw [funext_iff]; decide),
      if_pos (show A *ᵥ b = 1 by rw [funext_iff]; decide),atoms.1,atoms.2.1]
    · norm_num
    intro x hx
    simp at hx
    split
    · exact atoms.2.2 _ (by assumption) hx.1 hx.2
    rfl
  refine ⟨?_,?_,?_,e,?_⟩
  · norm_num [P,Three.mean,bit]
  · norm_num [P,Three.mean,bit]
  · unfold Central
    ext i
    fin_cases i
    norm_num [P,Three.mean,bit,A,mulVec,dotProduct,liftA,Fin.sum_univ_two]
  have off (x : Vec 2) (hx : x ∉ ({a} : Finset (Vec 2))) :
      (if A *ᵥ x = 1 then (x 0:ℝ)*joint P x/mass A P 1 else 0) = 0 := by
    simp only [mem_singleton] at hx
    split
    · by_cases t : x = b
      · simp [t,b]
      rw [atoms.2.2 x (by assumption) hx t,mul_zero,zero_div]
    rfl
  convert hasSum_sum_of_ne_finset_zero (L := .unconditional _) off using 1
  rw [sum_singleton,if_pos (show A *ᵥ a = 1 by rw [funext_iff]; decide),e,atoms.1]
  norm_num [a]

end Mass.Examples.Bits

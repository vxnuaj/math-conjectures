import BinaryFaces
import Mathlib.Tactic.FinCases
noncomputable section
open Finset Matrix Real
open scoped Matrix
namespace Mass.Examples

theorem offsetThirds (s : ℝ) :
    (∑ _ : Fin 3, ⌊1/3 + s⌋) ≠ 1 := by
  rw [Fin.sum_univ_three]
  omega

namespace Segment
def A : Mat 1 2 := !![1,2]
def b : Vec 1 := ![2]
def u : Vec 2 := ![2,1]
def left : Vec 2 := ![0,1]
def right : Vec 2 := ![2,0]

theorem acts (x : Vec 2) : (A *ᵥ x) 0 = x 0 + 2*x 1 := by
  norm_num [A,mulVec,dotProduct,Fin.sum_univ_two]

theorem fiberPair : fiber A (Icc 0 u) b = {left,right} := by
  have hl : left ∈ fiber A (Icc 0 u) b := by
    simp only [fiber,mem_filter,mem_Icc,Pi.le_def,funext_iff]
    decide
  have hr : right ∈ fiber A (Icc 0 u) b := by
    simp only [fiber,mem_filter,mem_Icc,Pi.le_def,funext_iff]
    decide
  ext x
  simp only [mem_insert,mem_singleton]
  constructor
  · intro hx
    obtain ⟨box,e⟩ := mem_filter.mp hx
    have k : x 0 + 2*x 1 = 2 := (acts x).symm.trans (congrFun e 0)
    have g : 0 ≤ x 1 := (mem_Icc.mp box).1 1
    have h : x 1 ≤ 1 := (mem_Icc.mp box).2 1
    rcases (show x 1 = 1 ∨ x 1 = 0 by omega) with v|v
    · left
      ext i
      fin_cases i <;> simp [left] <;> omega
    right
    ext i
    fin_cases i <;> simp [right] <;> omega
  rintro (rfl|rfl)
  · exact hl
  exact hr

theorem integral :
    convexHull ℝ (liftV '' (↑(fiber A (Icc 0 u) b) : Set (Vec 2))) = boxFiber A 0 u b := by
  apply le_antisymm (hullSubset _ _ _ _)
  intro x hx
  have g := hx.1.1 1
  have h := hx.1.2 1
  have e := congrFun (show liftA A *ᵥ x = liftV b from hx.2) 0
  norm_num [A,u,b,liftV,liftA,mulVec,dotProduct,Fin.sum_univ_two] at e g h
  apply mem_convexHull_iff.mpr
  intro C sub c
  have p : liftV left ∈ C := sub ⟨left,by simp [fiberPair],rfl⟩
  have q : liftV right ∈ C := sub ⟨right,by simp [fiberPair],rfl⟩
  have t := c p q g (sub_nonneg.mpr h) (by ring)
  have eq : x 1 • liftV left + (1 - x 1) • liftV right = x := by
    ext i
    fin_cases i <;> norm_num [left,right,liftV]
    linarith
  rwa [eq] at t

theorem cut : ¬BoxIntegral A 0 u b := by
  intro h
  have a := h ![1,0] ![1,1] (by rw [Pi.le_def]; decide) (by rw [Pi.le_def]; decide)
  have z : fiber A (Icc ![1,0] ![1,1]) b = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨box,e⟩ := mem_filter.mp hx
    have lo : 1 ≤ x 0 := (mem_Icc.mp box).1 0
    have hi : x 0 ≤ 1 := (mem_Icc.mp box).2 0
    have k : x 0 + 2*x 1 = 2 := (acts x).symm.trans (congrFun e 0)
    omega
  have eq : (![1,1/2] : Param 2) ∈ boxFiber A ![1,0] ![1,1] b := by
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro i; fin_cases i <;> norm_num [liftV]
    · intro i; fin_cases i <;> norm_num [liftV]
    · ext i
      fin_cases i
      norm_num [A,b,liftV,liftA,mulVec,dotProduct,Fin.sum_univ_two]
  rw [← a,z] at eq
  simp at eq

theorem forced {x : Vec 2} (e : A *ᵥ x = b) :
    (1:ℝ) ≤ ((x 0:ℝ) - 1)^2 := by
  have k : x 0 + 2*x 1 = 2 := (acts x).symm.trans (congrFun e 0)
  rcases (show x 0 ≤ 0 ∨ 2 ≤ x 0 by omega) with h|h
  · nlinarith [show (x 0:ℝ) ≤ 0 by exact_mod_cast h]
  nlinarith [show (2:ℝ) ≤ x 0 by exact_mod_cast h]

end Segment
end Mass.Examples

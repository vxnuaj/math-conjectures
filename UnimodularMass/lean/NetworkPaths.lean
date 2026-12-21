import LaminarEntropy
/-! Vertices are 0 through v. The v tree edges point from j+1 to
a parent with smaller index. The path is a finite set of tree edges. -/
noncomputable section
open Finset Matrix Real
open scoped Matrix
namespace Mass.Network
open Laminar Hierarchy
variable {v c : ℕ} {K : Type} [DecidableEq K] [Fintype K]

structure Rooted (v : ℕ) where
  parent : Fin v → Fin (v+1)
  earlier : ∀ i, parent i < i.succ

namespace Rooted
variable (P : Rooted v)

def path (a : Fin (v+1)) : Finset (Fin v) :=
  match a with
  | ⟨0,_⟩ => ∅
  | ⟨j+1,hj⟩ =>
    let i : Fin v := ⟨j,by omega⟩
    insert i (path (P.parent i))
termination_by a.val
decreasing_by exact P.earlier i

theorem pathRoot : P.path 0 = ∅ := by rw [path.eq_def]; rfl

theorem pathSucc (i : Fin v) : P.path i.succ = insert i (P.path (P.parent i)) := by
  rw [path.eq_def]; rfl

variable {i j : Fin v} {a : Fin (v+1)}

theorem leVertex (h : i ∈ P.path a) : i.succ ≤ a := by
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    cases a using Fin.cases with
    | zero => simp [pathRoot] at h
    | succ j =>
      rw [pathSucc,mem_insert] at h
      rcases h with rfl|e
      · exact le_rfl
      exact (ih _ (P.earlier j) e).trans (P.earlier j).le

theorem notParent (i : Fin v) : i ∉ P.path (P.parent i) :=
  fun h => not_le.mpr (P.earlier i) (P.leVertex h)

theorem ancestor (hi : i ∈ P.path j.succ) (hj : j ∈ P.path a) : i ∈ P.path a := by
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    cases a using Fin.cases with
    | zero => simp [pathRoot] at hj
    | succ k =>
      rw [pathSucc,mem_insert] at hj
      rcases hj with rfl|e
      · exact hi
      rw [pathSucc]
      exact mem_insert_of_mem (ih _ (P.earlier k) e)

theorem comparable (hi : i ∈ P.path a) (hj : j ∈ P.path a) (e : i ≤ j) :
    i ∈ P.path j.succ := by
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    cases a using Fin.cases with
    | zero => simp [pathRoot] at hi
    | succ k =>
      rw [pathSucc,mem_insert] at hj
      rcases hj with rfl|h
      · exact hi
      rw [pathSucc,mem_insert] at hi
      rcases hi with rfl|f
      · have a := P.leVertex h
        have d := P.earlier i
        exact (not_le.mpr d ((show i.succ ≤ j.succ from Nat.succ_le_succ e).trans a)).elim
      exact ih _ (P.earlier k) f h

def below {I : Type} [Fintype I] (location : I → Fin (v+1)) (i : Fin v) :=
  univ.filter fun e => i ∈ P.path (location e)

theorem nestedBelow {I : Type} [Fintype I] (location : I → Fin (v+1)) :
    nested (P.below location) := by
  intro i j
  by_cases h : Disjoint (P.below location i) (P.below location j)
  · exact Or.inr (Or.inr h)
  obtain ⟨x,hx,hy⟩ := not_disjoint_iff.mp h
  rcases le_total i j with e|e
  · have a := P.comparable (mem_filter.mp hx).2 (mem_filter.mp hy).2 e
    exact Or.inr (Or.inl fun _ hm => mem_filter.mpr ⟨mem_univ _,P.ancestor a (mem_filter.mp hm).2⟩)
  have a := P.comparable (mem_filter.mp hy).2 (mem_filter.mp hx).2 e
  exact Or.inl fun _ hm => mem_filter.mpr ⟨mem_univ _,P.ancestor a (mem_filter.mp hm).2⟩

end Rooted
end Mass.Network

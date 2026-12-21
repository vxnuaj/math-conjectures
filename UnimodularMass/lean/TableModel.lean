import TablePivot
noncomputable section
open Finset Matrix Real
open scoped Matrix
namespace Mass.Tables.Selected
open Laminar Hierarchy
variable {h m : ℕ}

def blocks (h m : ℕ) : Fin ((h+1)*m) → Finset (Index h m) :=
  flatten fun j => Fin.lastCases (col j) (fun i => {(i,j)})

def reverse (h m : ℕ) : Fin ((h+1)*m) → Bool :=
  flatten fun _ => Fin.lastCases true (fun _ => false)

theorem laminar (h m : ℕ) : nested (blocks h m) := by
  intro i j
  obtain ⟨⟨a,b⟩,rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨c,d⟩,rfl⟩ := finProdFinEquiv.surjective j
  change blocks h m (cell a b) ⊆ blocks h m (cell c d) ∨
    blocks h m (cell c d) ⊆ blocks h m (cell a b) ∨
    Disjoint (blocks h m (cell a b)) (blocks h m (cell c d))
  rw [blocks,flatCell,flatCell]
  have s {J : Type} [DecidableEq J] (x : J) (S : Finset J) :
      {x} ⊆ S ∨ Disjoint {x} S := by simp only [singleton_subset_iff,disjoint_singleton_left]; exact em _
  cases a using Fin.lastCases with
  | cast a =>
    rw [Fin.lastCases_castSucc]
    exact (s _ _).imp_right Or.inr
  | last =>
    rw [Fin.lastCases_last]
    cases c using Fin.lastCases with
    | cast c =>
      rw [Fin.lastCases_castSucc]
      exact Or.inr ((s _ _).imp_right (fun e => e.symm))
    | last =>
      rw [Fin.lastCases_last]
      by_cases e : b = d
      · rw [e]; exact Or.inl Subset.rfl
      exact Or.inr (Or.inr (disjoint_left.mpr fun _ x y => e
        (((mem_filter.mp x).2).symm.trans (mem_filter.mp y).2)))

theorem fillMove (y : Index h m → ℤ) :
    moves (blocks h m) (reverse h m) y = fill 0 y := by
  apply gridExt
  intro i j
  cases i using Fin.lastCases with
  | cast i => simp [moves,blocks,reverse,flatCell,orient,Hierarchy.read,fill]
  | last => simp [moves,blocks,reverse,flatCell,orient,fill,main]

def model (j : Fin m) : Model (marginMatrix (h+1) m) (rows h m) where
  back := star j
  sets := blocks h m
  flip := reverse h m
  lam := laminar h m
  inner y h := by rw [fillMove,noMargins h]
  inj y _ z _ e := by
    rw [fillMove,fillMove] at e
    exact (topFill _ y).symm.trans ((congrArg top e).trans (topFill _ z))
  full x := by
    obtain ⟨y,hy,e⟩ := starSplit j x
    exact ⟨y,hy,by rw [fillMove]; exact e⟩

end Mass.Tables.Selected

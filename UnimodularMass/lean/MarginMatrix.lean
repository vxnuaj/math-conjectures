import BipartiteTU
noncomputable section
open Finset Matrix Real
open scoped Matrix
namespace Mass.Tables
variable {h m : ℕ}

def cell (i : Fin h) (j : Fin m) := finProdFinEquiv (i,j)

abbrev Grid (h m : ℕ) (K : Type) := Fin m → Fin h → K

def columns {K : Type} (x : Fin (h*m) → K) (j : Fin m) (i : Fin h) := x (cell i j)

def flatten {K : Type} (x : Grid h m K) (l : Fin (h*m)) :=
  x (finProdFinEquiv.symm l).2 (finProdFinEquiv.symm l).1

theorem flatCell {K : Type} (x : Grid h m K) (i : Fin h) (j : Fin m) :
    flatten x (cell i j) = x j i := by simp [flatten,cell]

theorem flatCols {K : Type} (x : Fin (h*m) → K) : flatten (columns x) = x := by
  ext l
  simp only [flatten,columns,cell,Prod.mk.eta,Equiv.apply_symm_apply]

theorem colsFlat {K : Type} (x : Grid h m K) : columns (flatten x) = x :=
  funext fun j => funext fun i => flatCell _ i j

theorem gridExt {K : Type} {x y : Fin (h*m) → K}
    (e : ∀ i j, x (cell i j) = y (cell i j)) : x = y := by
  have hxy : columns x = columns y := funext fun j => funext fun i => e i j
  exact (flatCols x).symm.trans ((congrArg flatten hxy).trans (flatCols y))

theorem sumCells {K : Type} [AddCommMonoid K] (f : Fin (h*m) → K) :
    ∑ l, f l = ∑ j : Fin m, ∑ i : Fin h, f (cell i j) := by
  rw [← finProdFinEquiv.sum_comp f,Fintype.sum_prod_type_right]
  rfl

theorem sep (i : Fin h) (j : Fin m) : Fin.castAdd m i ≠ Fin.natAdd h j := by
  intro e
  have a := congrArg Fin.val e
  simp at a
  omega

def sign (h m : ℕ) : Fin (h+m) → ℤ := Fin.addCases (fun _ => 1) (fun _ => -1)

theorem marginTU (h m : ℕ) : (marginMatrix h m).IsTotallyUnimodular := by
  apply bipartite (L := fun i : Fin (h*m) => Fin.castAdd m (finProdFinEquiv.symm i).1)
    (R := fun i : Fin (h*m) => Fin.natAdd h (finProdFinEquiv.symm i).2) (sign h m)
  · intro i; cases i using Fin.addCases <;> simp [sign]
  · intro j; simp [sign]
  · intro j; simp [sign]

theorem rowEntry (r i : Fin h) (j : Fin m) :
    marginMatrix h m (Fin.castAdd m r) (cell i j) = if r = i then 1 else 0 := by
  simp only [marginMatrix,of_apply,cell,Equiv.symm_apply_apply]
  simp [sep]

theorem colEntry (r j : Fin m) (i : Fin h) :
    marginMatrix h m (Fin.natAdd h r) (cell i j) = if r = j then 1 else 0 := by
  simp only [marginMatrix,of_apply,cell,Equiv.symm_apply_apply]
  simp [Ne.symm (sep i r)]

theorem rowSum (x : Vec (h*m)) (r : Fin h) :
    (marginMatrix h m *ᵥ x) (Fin.castAdd m r) = ∑ j : Fin m, x (cell r j) := by
  rw [mulVec,dotProduct,sumCells]
  simp [rowEntry,ite_mul]

theorem colSum (x : Vec (h*m)) (r : Fin m) :
    (marginMatrix h m *ᵥ x) (Fin.natAdd h r) = ∑ i : Fin h, x (cell i r) := by
  rw [mulVec,dotProduct,sumCells,sum_comm]
  simp [colEntry,ite_mul]

theorem satisfies (x : Vec (h*m)) (b : Vec (h+m)) :
    marginMatrix h m *ᵥ x = b ↔
    (∀ i : Fin h, ∑ j : Fin m, x (cell i j) = b (Fin.castAdd m i)) ∧
    (∀ j : Fin m, ∑ i : Fin h, x (cell i j) = b (Fin.natAdd h j)) := by
  constructor
  · intro e
    exact ⟨fun i => by rw [← rowSum,e], fun j => by rw [← colSum,e]⟩
  rintro ⟨r,c⟩
  ext i
  cases i using Fin.addCases
  · rw [rowSum,r]
  · rw [colSum,c]
end Mass.Tables

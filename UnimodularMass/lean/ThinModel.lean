import TableModel
/-! A single zero label covers systems where the demand already
determines every coordinate. This includes empty tables. -/
noncomputable section
open Finset Matrix Real
open scoped Matrix
namespace Mass.Tables
open Laminar Hierarchy
variable {h m : ℕ}

def trivialModel {r n : ℕ} (A : Mat r n) (T : Mat n r)
    (e : ∀ x, T *ᵥ (A *ᵥ x) = x) : Model A (id : Unit → Unit) where
  back := T
  sets _ := ∅
  flip _ := false
  lam _ _ := Or.inl Subset.rfl
  inner y _ := by
    have a : moves (fun _ : Fin n => ∅) (fun _ => false) y = 0 := by
      ext i; simp [moves,orient,Hierarchy.read]
    rw [a,mulVec_zero]
  inj y hy z hz _ := by
    funext i
    simpa [Hierarchy.read,byLabel] using (hy i).trans (hz i).symm
  full x := by
    refine ⟨0,fun i => by simp [Hierarchy.read],?_⟩
    ext i; rw [e]; simp [moves,orient,Hierarchy.read]

def repeatCol (b : Vec (h+m)) : Vec (h*m) :=
  flatten fun j _ => b (Fin.natAdd h j)

theorem backCol (e : h ≤ 1 ∨ m = 0) (x : Vec (h*m)) :
    repeatCol (marginMatrix h m *ᵥ x) = x := by
  apply gridExt
  intro i j
  rw [repeatCol,flatCell,colSum]
  rw [sum_eq_single_of_mem i (mem_univ i)]
  intro k _ n
  have a := j.isLt
  exact (n (Fin.ext (by omega))).elim

def thinModel (e : h ≤ 1 ∨ m = 0) : Model (marginMatrix h m) (id : Unit → Unit) :=
  let t : Mat (h*m) (h+m) := Moving.asMatrix repeatCol (by intro a b; rfl)
  trivialModel _ t (fun x => (Moving.asMatrixApply _ _ _).trans (backCol e x))

end Mass.Tables

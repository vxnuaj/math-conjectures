import MovingTransfer
/-! A star of one row and one column gives an integral section for tables.
The remaining degrees are m, one per selected row. -/
noncomputable section
open Finset Matrix Real
open scoped Matrix
namespace Mass.Tables.Selected
open Laminar Hierarchy
variable {h m : ℕ}

def pivot (j : Fin m) (b : Vec (h+1+m)) (i : Index h m) :=
  if i.2 = j then sums b i.1 else 0

theorem addFill (a b : Vec (h+1+m)) (x y : Index h m → ℤ) :
    fill (a+b) (x+y) = fill a x + fill b y := by
  apply gridExt
  intro i j
  cases i using Fin.lastCases with
  | last =>
    rw [Pi.add_apply,lowFill,lowFill,lowFill]
    simp only [main,Pi.add_apply,Hierarchy.read,sum_add_distrib]
    abel
  | cast i =>
    rw [Pi.add_apply]
    simp only [fill,flatCell,Fin.lastCases_castSucc,Pi.add_apply]

theorem pivotAdd (j : Fin m) (a b : Vec (h+1+m)) :
    pivot j (a+b) = pivot j a + pivot j b := by
  funext i
  by_cases e : i.2 = j <;> simp [pivot,e,sums]

theorem pivotRow (j : Fin m) (b : Vec (h+1+m)) (i : Fin h) :
    read (pivot j b) (byLabel (rows h m) i) = sums b i := by
  rw [Hierarchy.read,rowSum']
  simp [pivot]

def star (j : Fin m) : Mat ((h+1)*m) (h+1+m) := Moving.asMatrix (fun a => fill a (pivot j a))
  (by intro x y; rw [pivotAdd,addFill])

theorem starValue (j : Fin m) (b : Vec (h+1+m)) : star j *ᵥ b = fill b (pivot j b) :=
  Moving.asMatrixApply _ _ _

theorem starSplit (j : Fin m) (x : Vec ((h+1)*m)) : ∃ y, neutral (rows h m) y ∧
    x = star j *ᵥ (marginMatrix (h+1) m *ᵥ x) + fill 0 y := by
  let b := marginMatrix (h+1) m *ᵥ x
  refine ⟨top x - pivot j b,fun i => ?_,?_⟩
  · simp only [Hierarchy.read,Pi.sub_apply,sum_sub_distrib]
    exact sub_eq_zero.mpr ((upperRow x i).trans (pivotRow j b i).symm)
  change x = star j *ᵥ b + _
  rw [starValue,← addFill,add_zero,add_sub_cancel]
  exact (fillTop x).symm

theorem noMargins {y : Index h m → ℤ} (e : neutral (rows h m) y) :
    marginMatrix (h+1) m *ᵥ fill 0 y = 0 := by
  have hz : liftV 0 ∈ boxFiber (marginMatrix (h+1) m) 0 0 0 :=
    (liftBox _).mpr (mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,le_rfl⟩,mulVec_zero _⟩)
  exact fillSums hz e

end Mass.Tables.Selected

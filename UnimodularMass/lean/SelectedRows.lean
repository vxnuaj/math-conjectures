import GroupTree
import LabelCounts
/-! Represent all but the last row by leaves. Labels are rows and every
column block will be a node of a common hierarchy. -/
noncomputable section
open Finset Matrix Real
open scoped Matrix
namespace Mass.Tables.Selected
open Hierarchy Info
variable {h m : ℕ}

abbrev Index (h m : ℕ) := Fin h × Fin m

def top {K : Type} (x : Fin ((h+1)*m) → K) (e : Index h m) := x (cell e.1.castSucc e.2)

def col (j : Fin m) : Finset (Index h m) := byLabel Prod.snd j

def rows (h m : ℕ) := Prod.fst (α := Fin h) (β := Fin m)

def sums (b : Vec (h+1+m)) (i : Fin h) := b (Fin.castAdd m i.castSucc)

def main (b : Vec (h+1+m)) (j : Fin m) := b (Fin.natAdd (h+1) j)

def fill (b : Vec (h+1+m)) (x : Index h m → ℤ) : Vec ((h+1)*m) :=
  flatten fun j => Fin.lastCases (main b j - read x (col j)) (fun i => x (i,j))

theorem colSum' {K : Type} [AddCommMonoid K] (x : Index h m → K) (j : Fin m) :
    ∑ i ∈ col j, x i = ∑ i, x (i,j) := by
  simp [col,byLabel,sum_filter,Fintype.sum_prod_type]

theorem rowSum' {K : Type} [AddCommMonoid K] (x : Index h m → K) (i : Fin h) :
    ∑ j ∈ byLabel (rows h m) i, x j = ∑ j, x (i,j) := by
  rw [byLabel,sum_filter,Fintype.sum_prod_type_right]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_eq_single_of_mem i (mem_univ i)]
  · simp [rows]
  exact fun k _ ne => if_neg ne

theorem rowSize (h m : ℕ) : sized (rows h m) (fun _ => m) := by
  intro i
  simpa using (rowSum' (fun _ => 1 : Index h m → ℕ) i).le

theorem columnsIn (a : 0 < h) (b : 0 < m) :
    ∃ F, Tree (univ : Finset (Index h m)) F ∧ ∀ j, col j ∈ nodes univ F := by
  haveI : Nonempty (Fin m) := ⟨⟨0,b⟩⟩
  exact grouped Prod.snd fun j => ⟨(⟨0,a⟩,j),rfl⟩

theorem topFill (b : Vec (h+1+m)) (x : Index h m → ℤ) : top (fill b x) = x := by
  funext e
  rw [top,fill,flatCell,Fin.lastCases_castSucc]

theorem lowFill (b : Vec (h+1+m)) (x : Index h m → ℤ) (j : Fin m) :
    fill b x (cell (Fin.last h) j) = main b j - read x (col j) := by
  rw [fill,flatCell,Fin.lastCases_last]

theorem upperRow (x : Vec ((h+1)*m)) (i : Fin h) :
    read (top x) (byLabel (rows h m) i) = sums (marginMatrix (h+1) m *ᵥ x) i := by
  rw [Hierarchy.read,rowSum',sums,rowSum]
  rfl

theorem lowRow {x : Vec ((h+1)*m)} {b : Vec (h+1+m)}
    (e : marginMatrix (h+1) m *ᵥ x = b) (j : Fin m) :
    x (cell (Fin.last h) j) = main b j - read (top x) (col j) := by
  rw [Hierarchy.read,colSum',eq_sub_iff_add_eq,main,← e,colSum,Fin.sum_univ_castSucc,add_comm]
  rfl

theorem fillTop (x : Vec ((h+1)*m)) :
    fill (marginMatrix (h+1) m *ᵥ x) (top x) = x := by
  apply gridExt
  intro i j
  cases i using Fin.lastCases with
  | last => rw [lowFill,← lowRow rfl]
  | cast i => exact congrFun (topFill _ _) (i,j)

end Mass.Tables.Selected

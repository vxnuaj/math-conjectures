import SelectedRows
/-! The omitted row is recovered by an affine reflection of every
column subtree. Its total is then forced. -/
noncomputable section
open Finset Matrix Real
open scoped Matrix
namespace Mass.Tables.Selected
open Hierarchy Info
variable {h m : ℕ}
variable {F : Finset (Fork (Index h m))} {z : Param ((h+1)*m)} {l u : Vec ((h+1)*m)}
  {b : Vec (h+1+m)} {x : Index h m → ℤ}

theorem quotas (hz : z ∈ boxFiber (marginMatrix (h+1) m) l u b) :
    quota (rows h m) (top z) (sums b) := by
  intro i
  rw [Hierarchy.value,rowSum']
  exact realRow hz i.castSucc

theorem realLow (hz : z ∈ boxFiber (marginMatrix (h+1) m) l u b) (j : Fin m) :
    z (cell (Fin.last h) j) = (main b j:ℝ) - Hierarchy.value (top z) (col j) := by
  have e := realCol hz j
  rw [Fin.sum_univ_castSucc] at e
  rw [Hierarchy.value,colSum',eq_sub_iff_add_eq,add_comm]
  exact e

theorem lastTotal (hz : z ∈ boxFiber (marginMatrix (h+1) m) l u b) :
    ∑ j, main b j - ∑ i, sums b i = b (Fin.castAdd m (Fin.last h)) := by
  apply Int.cast_injective (α := ℝ)
  rw [Int.cast_sub,Int.cast_sum,Int.cast_sum,← realRow hz]
  simp_rw [realLow hz]
  rw [sum_sub_distrib]
  congr 1
  simp only [Hierarchy.value,colSum']
  rw [sum_comm (s := (univ : Finset (Fin m)))]
  exact sum_congr rfl fun i _ => (realRow hz i.castSucc).symm

theorem fillSums (hz : z ∈ boxFiber (marginMatrix (h+1) m) l u b)
    (r : ∀ i, read x (byLabel (rows h m) i) = sums b i) :
    marginMatrix (h+1) m *ᵥ fill b x = b := by
  apply (satisfies _ _).mpr
  constructor
  · intro i
    cases i using Fin.lastCases with
    | last =>
      simp_rw [lowFill]
      rw [sum_sub_distrib,← lastTotal hz]
      congr 1
      simp only [Hierarchy.read,colSum']
      rw [sum_comm]
      exact sum_congr rfl fun i _ => by rw [← rowSum',← r]; rfl
    | cast i =>
      rw [← rowSum]
      change sums (marginMatrix (h+1) m *ᵥ fill b x) i = sums b i
      rw [← upperRow,topFill,r]
  intro j
  rw [Fin.sum_univ_castSucc,lowFill]
  have e : ∑ i : Fin h, fill b x (cell i.castSucc j) = read x (col j) := by
    rw [Hierarchy.read,colSum']
    exact sum_congr rfl fun i _ => congrFun (topFill b x) (i,j)
  rw [e,add_sub_cancel]
  rfl

theorem complement {v : ℝ} {k : ℤ} (e : ⌊v⌋ ≤ k ∧ k ≤ ⌈v⌉) (c : ℤ) :
    ⌊(c:ℝ)-v⌋ ≤ c-k ∧ c-k ≤ ⌈(c:ℝ)-v⌉ := by
  rw [sub_eq_neg_add,Int.floor_add_intCast,Int.ceil_add_intCast,Int.floor_neg,Int.ceil_neg]
  omega
end Mass.Tables.Selected

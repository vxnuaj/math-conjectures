import SelectedMargins
/-! Check the full two-sided box, including the recovered row. -/
noncomputable section
open Finset Matrix Real
open scoped Matrix
namespace Mass.Tables.Selected
open Hierarchy Info
variable {h m : ℕ}
variable {F : Finset (Fork (Index h m))} {z : Param ((h+1)*m)} {l u : Vec ((h+1)*m)}
  {b : Vec (h+1+m)} {x : Index h m → ℤ}

variable {C : Finset (Vec ((h+1)*m))} {Q : Vec ((h+1)*m) → ℝ}

theorem fillNear (hz : z ∈ boxFiber (marginMatrix (h+1) m) l u b)
    (t : Tree univ F) (a : ∀ j, col j ∈ nodes univ F)
    (e : Legal (rows h m) (sums b) (top z) F x) (i : Fin ((h+1)*m)) :
    ⌊z i⌋ ≤ fill b x i ∧ fill b x i ≤ ⌈z i⌉ := by
  obtain ⟨⟨r,j⟩,rfl⟩ := finProdFinEquiv.surjective i
  change ⌊z (cell r j)⌋ ≤ fill b x (cell r j) ∧ fill b x (cell r j) ≤ ⌈z (cell r j)⌉
  cases r using Fin.lastCases with
  | last =>
    rw [lowFill,realLow hz]
    exact complement (e.2 _ (a j)) _
  | cast r =>
    have v := e.2 _ (t.contains (mem_univ (r,j)))
    rw [show fill b x (cell r.castSucc j) = x (r,j) from congrFun (topFill b x) (r,j)]
    simpa only [Hierarchy.value,Hierarchy.read,sum_singleton,top] using v

theorem coversFiber (hz : z ∈ boxFiber (marginMatrix (h+1) m) l u b)
    (t : Tree univ F) (a : ∀ j, col j ∈ nodes univ F) :
    covers (fiber (marginMatrix (h+1) m) (Icc l u) b) top (rows h m) (sums b) (top z) F := by
  intro x e
  refine ⟨fill b x,mem_filter.mpr ⟨?_,fillSums hz e.1⟩,topFill _ _⟩
  exact mem_Icc.mpr ⟨fun i => (Int.le_floor.mpr (hz.1.1 i)).trans (fillNear hz t a e i).1,
    fun i => (fillNear hz t a e i).2.trans (Int.ceil_le.mpr (hz.1.2 i))⟩

theorem omittedNear (hz : z ∈ boxFiber (marginMatrix (h+1) m) l u b)
    (q : Matches (fiber (marginMatrix (h+1) m) (Icc l u) b) Q top
      (rows h m) (sums b) (top z) F)
    (j : Fin m) (e : col j ∈ nodes univ F) :
    Near (fiber (marginMatrix (h+1) m) (Icc l u) b) Q
      (fun y => y (cell (Fin.last h) j)) (z (cell (Fin.last h) j)) := by
  rw [realLow hz]
  have p := q.near _ e
  constructor
  · rw [sum_congr (rfl : fiber (marginMatrix (h+1) m) (Icc l u) b =
        fiber (marginMatrix (h+1) m) (Icc l u) b) (fun y hy => congrArg (fun k : ℤ => Q y * (k:ℝ))
      (lowRow (x := y) (b := b) (mem_filter.mp hy).2 j))]
    simp only [Int.cast_sub,mul_sub,sum_sub_distrib,← sum_mul,q.law.norm,one_mul,p.mean]
  intro y hy n
  rw [lowRow (mem_filter.mp hy).2]
  exact complement (p.small y hy n) _

theorem cellNear (hz : z ∈ boxFiber (marginMatrix (h+1) m) l u b)
    (t : Tree univ F) (a : ∀ j, col j ∈ nodes univ F)
    (q : Matches (fiber (marginMatrix (h+1) m) (Icc l u) b) Q top
      (rows h m) (sums b) (top z) F) (i : Fin ((h+1)*m)) :
    Near (fiber (marginMatrix (h+1) m) (Icc l u) b) Q (fun y => y i) (z i) := by
  obtain ⟨⟨r,j⟩,rfl⟩ := finProdFinEquiv.surjective i
  cases r using Fin.lastCases with
  | last => exact omittedNear hz q j (a j)
  | cast i =>
    simpa only [Hierarchy.read,Hierarchy.value,sum_singleton,top,cell] using
      q.near _ (t.contains (mem_univ (i,j)))
end Mass.Tables.Selected

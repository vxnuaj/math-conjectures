import ColumnLabels
noncomputable section
open Finset Matrix Real
open scoped Matrix
namespace Mass.Tables
variable {h m : ℕ}

open Info
variable {z : Param (h*m)} {S : Finset ℝ} {w : ℝ → ℝ}
  {l u : Vec (h*m)} {b : Vec (h+m)} {L E : ℝ}

theorem realRow (hz : z ∈ boxFiber (marginMatrix h m) l u b) (i : Fin h) :
    ∑ j : Fin m, z (cell i j) = b (Fin.castAdd m i) := by
  have e := congrFun (show liftA (marginMatrix h m) *ᵥ z = liftV b from hz.2) (Fin.castAdd m i)
  rw [mulVec,dotProduct,sumCells] at e
  simpa [liftA,liftV,rowEntry,ite_mul] using e

theorem realCol (hz : z ∈ boxFiber (marginMatrix h m) l u b) (j : Fin m) :
    ∑ i : Fin h, columns z j i = b (Fin.natAdd h j) := by
  have e := congrFun (show liftA (marginMatrix h m) *ᵥ z = liftV b from hz.2) (Fin.natAdd h j)
  rw [mulVec,dotProduct,sumCells,sum_comm] at e
  simpa [liftA,liftV,colEntry,ite_mul,columns] using e

def incidences (h m : ℕ) (_ : Fin m) (a : Label h) := bit a

def slotSize (z : Param (h*m)) (b : Vec (h+m)) (j : Fin m) :=
  (b (Fin.natAdd h j) - ∑ i : Fin h, ⌊z (cell i j)⌋).toNat

def rowTarget (z : Param (h*m)) (b : Vec (h+m)) (i : Fin h) :=
  (b (Fin.castAdd m i) - ∑ j : Fin m, ⌊z (cell i j)⌋).toNat

theorem colExact (hz : z ∈ boxFiber (marginMatrix h m) l u b)
    (hc : Cuts S w) {j : Fin m} {a : Label h} (ha : a ∈ options z S j) :
    ∑ i, restore (columns z j) a i = b (Fin.natAdd h j) := by
  obtain ⟨s,hs,e⟩ := optionRound hc ha
  rw [e]
  exact roundedSum (realCol hz j) (hc.range s hs)

theorem slotTotal (hz : z ∈ boxFiber (marginMatrix h m) l u b)
    (hc : Cuts S w) (j : Fin m) :
    Stable.total (options z S j) (incidences h m j) (slotSize z b j) := by
  intro a ha
  have t := colExact hz hc ha
  simp only [restore,columns,sum_add_distrib,← Nat.cast_sum] at t
  rw [slotSize,← t,add_sub_cancel_left,Int.toNat_natCast]
  rfl

theorem rowCast (hz : z ∈ boxFiber (marginMatrix h m) l u b) (i : Fin h) :
    (rowTarget z b i : ℤ) = b (Fin.castAdd m i) - ∑ j : Fin m, ⌊z (cell i j)⌋ := by
  apply Int.toNat_of_nonneg
  apply sub_nonneg.mpr
  apply Int.cast_le (R := ℝ) |>.mp
  rw [Int.cast_sum,← realRow hz]
  exact sum_le_sum fun _ _ => Int.floor_le _

theorem labelAverages (hz : z ∈ boxFiber (marginMatrix h m) l u b) (hc : Cuts S w)
    (av : prefixMeans S w z) :
    Assignment.averages (options z S) (probs z S w) (incidences h m) (rowTarget z b) := by
  intro i
  simp only [incidences,labelMean hc av,sum_sub_distrib,realRow hz]
  have e := congrArg (Int.cast : ℤ → ℝ) (rowCast hz i)
  push_cast at e
  exact e.symm

theorem colNear (hc : Cuts S w) {x : Labels h m} (hx : ∀ j, x j ∈ options z S j) (r) :
    ⌊z r⌋ ≤ table z x r ∧ table z x r ≤ ⌈z r⌉ := by
  obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective r
  obtain ⟨s,hs,e⟩ := optionRound hc (hx j)
  change ⌊columns z j i⌋ ≤ columns (table z x) j i ∧ columns (table z x) j i ≤ ⌈columns z j i⌉
  rw [tableCols,e]
  exact roundedNear _ (hc.range _ hs) i

theorem inBoxOfNear {n : ℕ} {z : Param n} {l u x : Vec n}
    (hz : z ∈ Set.Icc (liftV l) (liftV u)) (r : ∀ i, ⌊z i⌋ ≤ x i ∧ x i ≤ ⌈z i⌉) :
    x ∈ Icc l u := mem_Icc.mpr ⟨fun i => (Int.le_floor.mpr (hz.1 i)).trans (r i).1,
      fun i => (r i).2.trans (Int.ceil_le.mpr (hz.2 i))⟩

theorem exactMargins (hz : z ∈ boxFiber (marginMatrix h m) l u b) (hc : Cuts S w)
    {x : Labels h m} (hx : x ∈ Assignment.exactSet (options z S) (incidences h m) (rowTarget z b)) :
    marginMatrix h m *ᵥ table z x = b := by
  obtain ⟨mem,e⟩ := mem_filter.mp hx
  apply (satisfies _ _).mpr
  constructor
  · intro i
    simp only [tableCell,sum_add_distrib,← Nat.cast_sum]
    have r : (∑ j : Fin m, bit (x j) i) = rowTarget z b i := congrFun e i
    rw [r,rowCast hz]
    omega
  · intro j
    change ∑ i, columns (table z x) j i = _
    rw [tableCols]
    exact colExact hz hc (Fintype.mem_piFinset.mp mem j)
end Mass.Tables

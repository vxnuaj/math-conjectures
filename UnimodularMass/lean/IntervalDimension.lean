import DimensionCounts
import WeightedDickson
noncomputable section
open Finset Real Matrix
open scoped Matrix
namespace Mass
variable {r n : ℕ} {A : Mat r n} {b : Vec r} {I : Fin n → Set ℤ} {l u : Vec n}

def inside (I : Fin n → Set ℤ) (l u : Vec n) := ∀ i, Set.Icc (l i) (u i) ⊆ I i

/-- The real central fiber, with each endpoint included when finite.
The bracketing definition treats rays, whole lines and empty intervals uniformly. -/
def realFiber (A : Mat r n) (I : Fin n → Set ℤ) (b : Vec r) : Set (Param n) :=
  {x | (∀ i, ∃ l ∈ I i, ∃ u ∈ I i, (l:ℝ) ≤ x i ∧ x i ≤ u) ∧ liftA A *ᵥ x = liftV b}

def intervalDim (A : Mat r n) (I : Fin n → Set ℤ) (b : Vec r) :=
  Module.finrank ℝ (vectorSpan ℝ (realFiber A I b))

def intervalIntegral (A : Mat r n) (I : Fin n → Set ℤ) (b : Vec r) :=
  ∀ l u, inside I l u → BoxIntegral A l u b

def uniformBalance (A : Mat r n) (I : Fin n → Set ℤ) (b : Vec r) (a : ℝ) :=
  ∀ l u, inside I l u → ∀ p, OnSet (Icc l u) p → meanOutput A (Icc l u) p b →
    balanceAt A (Icc l u) b p a

theorem realIncl (sub : inside I l u) : boxFiber A l u b ⊆ realFiber A I b := by
  intro x hx
  refine ⟨fun i => ?_,hx.2⟩
  have le : l i ≤ u i := Int.cast_le.mp (le_trans (hx.1.1 i) (hx.1.2 i) :
    (l i:ℝ) ≤ (u i:ℝ))
  exact ⟨_,sub i ⟨le_rfl,le⟩,_,sub i ⟨le,le_rfl⟩,hx.1.1 i,hx.1.2 i⟩

theorem dimLE (sub : inside I l u) : centralDim A l u b ≤ intervalDim A I b :=
  Submodule.finrank_mono (vectorSpan_mono ℝ (realIncl sub))

theorem uniformDim (hi : intervalIntegral A I b) :
    uniformBalance A I b (dimLoss (intervalDim A I b)) :=
  fun _ _ e _ hp hm => balanceMono (dimensionEntropy (hi _ _ e) hp hm) (dimLossMono (dimLE e))

theorem uniformCombined (tu : A.IsTotallyUnimodular) :
    uniformBalance A I b (min (rankCost A) (dimLoss (intervalDim A I b))) :=
  fun _ _ e _ hp hm => balanceMono (combinedEntropy tu hp hm)
    (min_le_min le_rfl (dimLossMono (dimLE e)))

end Mass

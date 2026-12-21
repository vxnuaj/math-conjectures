import IntrinsicCost
import SharpUpper
noncomputable section
open Finset Matrix Real
namespace Mass
open Discrete
variable {n r : ℕ} {A : Mat r n} {p : Fin n → Law} {b : Vec r}

theorem sharpWeaker (A : Mat r n) (p : Fin n → Law) : sharpCost A p ≤ entropyBound A p := by
  have lt : 0 < constant := by unfold constant; positivity
  have le : constant ≤ 4*π*exp 1 := by
    unfold constant
    exact mul_le_of_le_one_right (by positivity) (Real.sqrt_le_one.mpr (by norm_num))
  unfold sharpCost entropyBound
  gcongr

def imageBudget (A : Mat r n) (p : Fin n → Law) (b : Vec r) :=
  entropy (mapLaw (joint p) A.mulVec) + dimLoss (intervalDim A (supportIntervals p) b)

/-- One witness at the better of the refined bisection and image-entropy costs. -/
theorem localChoice (tu : A.IsTotallyUnimodular) (hb : Central A p b) :
    ∃ q, Witness A p b q ∧ First q ∧ avg q = means p ∧ convexOrder (joint p) q ∧
      ∃ d, HasSum (fun x => relative (q x) (joint p x)) d ∧
        -log (mass A p b) ≤ d ∧ d ≤ min (sharpCost A p) (imageBudget A p b) := by
  rcases le_total (sharpCost A p) (imageBudget A p b) with e|e
  · rw [min_eq_left e]
    exact signedLocal tu hb
  rw [min_eq_right e]
  obtain ⟨_,q,hq,t,ac,m,c,_,d,ds,lo,up,ub,_⟩ :=
    intrinsic (fun _ _ _ => boxOfTU tu) hb
  obtain ⟨mean,var⟩ := fromOrder hq m c
  have cost : d ≤ imageBudget A p b := up.trans ub
  exact ⟨q,⟨hq.nn,hq.norm,t,ac,mean,var,
    ⟨d,cost.trans (e.trans (sharpWeaker _ _)),ds⟩⟩,hq,m,c,d,ds,lo,cost⟩

theorem dimensionLocal (tu : A.IsTotallyUnimodular) (p : Fin n → Law)
    (b : Vec r) (hb : Central A p b) :
    1 / (√constant)^r / √(S A p).det ≤ mass A p b ∧
    mass A p b ≤ (⨆ y, mass A p y) ∧
    (⨆ y, mass A p y) ≤ 2^r / √(S A p).det ∧
    ∃ q, Witness A p b q ∧ First q ∧ avg q = means p ∧ convexOrder (joint p) q ∧
      ∃ d, HasSum (fun x => relative (q x) (joint p x)) d ∧
        -log (mass A p b) ≤ d ∧ d ≤ min (sharpCost A p) (imageBudget A p b) ∧
        d ≤ min ((log (S A p).det + r * log constant)/2)
          ((log (S A p).det + r * log (2*π*exp 1))/2 +
            dimLoss (intervalDim A (supportIntervals p) b)) := by
  obtain ⟨q,h,f,m,c,d,s,u,v⟩ := localChoice tu hb
  exact ⟨centralSharp tu p b hb,le_ciSup (show BddAbove (Set.range (mass A p)) from
    ⟨_,by rintro _ ⟨y,rfl⟩; exact upperSharp tu p y⟩) b,ciSup_le (upperSharp tu p),
    q,h,f,m,c,d,s,u,v,v.trans (min_le_min le_rfl
      (add_le_add_left (projectedEntropy hb) _))⟩

end Mass

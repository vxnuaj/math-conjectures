import InfiniteProduct
import OrderedLimit

noncomputable section
open Finset Real Matrix
namespace Mass
open Discrete
variable {n r : ℕ} {A : Mat r n} {p : Fin n → Law} {b : Vec r} {q : Vec n → ℝ}

theorem Witness.first (w : Witness A p b q) : First q := by
  refine ⟨⟨w.nonneg,w.prob⟩,fun i => ?_⟩
  apply ((w.mean i).summable.add (w.prob.summable.mul_left (p i).mean)).congr
  intro x
  unfold Trunc.x
  ring

theorem Witness.signed (w : Witness A p b q) (o : MarginalOrder p q) :
    convexOrder (joint p) q := by
  refine signOrder (jointFirst p) w.first ?_
  intro i G hG h0 v hv
  refine o i G hG h0 v ?_
  have h := (jointFirst p).projectSum (fun x => x i) (fun y => G y) hv
  rwa [jointMarginal] at h

theorem signedLocal (tu : A.IsTotallyUnimodular) (hb : Central A p b) :
    ∃ q, Witness A p b q ∧ First q ∧ avg q = means p ∧ convexOrder (joint p) q ∧
      ∃ d, HasSum (fun x => relative (q x) (joint p x)) d ∧
        -log (mass A p b) ≤ d ∧ d ≤ sharpCost A p := by
  obtain ⟨q,w,o,c⟩ := convexLocal tu p b hb
  exact ⟨q,w,w.first,(orderMean (jointFirst p) (w.signed o)).trans (jointAvg p),w.signed o,c⟩

end Mass

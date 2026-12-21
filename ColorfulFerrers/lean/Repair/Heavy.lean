import Repair.Prune
open Finset Function
open scoped Classical
noncomputable section
namespace Ferrers.Stab
open Dist
variable {I : Type} [Fintype I] [DecidableEq I] {V : I → Type} [∀ i, Fintype (V i)]
  (w : ∀ i, Dist (V i))

def heavyPairs (i j : I) (q : Dist (V i)) (P : Rel V) (t : ℝ) :=
  (w i).avg fun a => (tensor w).avg fun x => (tensor w).mass fun y =>
    P (update x i a) ∧ t ≤ (w j).mass (fun b =>
      ¬ P (update (update y j b) i a) ∧ profile i q P x (update y j b))

end Ferrers.Stab

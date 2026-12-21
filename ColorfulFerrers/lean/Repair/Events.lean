import Repair.Average

open Finset Function
open scoped Classical
noncomputable section
namespace Ferrers.Stab
open Dist
variable {I : Type} [Fintype I] [DecidableEq I] {V : I → Type} [∀ i, Fintype (V i)]
    [∀ i, DecidableEq (V i)] (w : ∀ i, Dist (V i))

/-- Probability of a failed restriction on a pair of independent product samples. -/
def risk (P : Rel V) :=
  ((tensor w).times (tensor w)).mass (fun z => failed univ P z.1 z.2)

/-- Inclusion of the two line traces on the support of the sampling law. -/
def profile (i : I) (q : Dist (V i)) (P : Rel V) (x y : Point V) :=
  ∀ b, 0 < q.p b → P (update x i b) → P (update y i b)

/-- Incomparability of two points after independently resampling coordinate j. -/
def incoherent (r : Point V → Point V → Prop) (j : I) :=
  (tensor w).avg fun x => (w j).avg fun a => (w j).mass fun b =>
    ¬r (update x j a) (update x j b) ∧ ¬r (update x j b) (update x j a)

end Ferrers.Stab

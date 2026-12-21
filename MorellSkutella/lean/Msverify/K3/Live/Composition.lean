/- End-to-end conditional compositions. See JointSelection.md and JointCarrier.md. -/
import Msverify.K3.Live.JointCarrier

namespace Msverify.JS

/-- Universal native no-gap assertion, restricted to positive tail remainder. -/
def Native : Prop :=
  ∀ (V A : Type) [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
      (tail head : A → V) (I : K3Instance tail head) (X : K3FractionalFlow tail head I),
    I.OpenRegime → T3NoGapAt X

theorem native_iff : Native ↔ Conjecture := by
  constructor
  · intro h V A fv fa ev ea t u I X ho
    exact (iff_noGap X ho).mpr (h V A t u I X ho)
  · intro h V A fv fa ev ea t u I X ho
    exact (iff_noGap X ho).mp (h V A t u I X ho)

theorem three_of_native (h : Native) : C1.ThreeDemands :=
  three_of_JS (native_iff.mp h)

theorem three_of_branches
    (h11 : Branch (fun m q => m = 1 ∧ q = 1))
    (h12 : Branch (fun m q => m = 1 ∧ 2 ≤ q))
    (h21 : Branch (fun m q => 2 ≤ m ∧ q = 1))
    (h22 : Branch (fun m q => 2 ≤ m ∧ 2 ≤ q)) : C1.ThreeDemands :=
  three_of_JS (cases_iff.mpr ⟨h11,h12,h21,h22⟩)

theorem three_of_Q2_and_branches
    (h2 : K3.Live.Q2) (h10 : K3.Live.Q2Ten)
    (h12 : Branch (fun m q => m = 1 ∧ 2 ≤ q))
    (h21 : Branch (fun m q => 2 ≤ m ∧ q = 1))
    (h22 : Branch (fun m q => 2 ≤ m ∧ 2 ≤ q)) : C1.ThreeDemands :=
  three_of_branches (K3.Live.first_branch h2 h10) h12 h21 h22

end Msverify.JS

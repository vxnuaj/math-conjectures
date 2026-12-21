/- Exact minimum within one specified topology. See VisitSplit.md. -/
import Msverify.Counterexample.VisitGraph
import Msverify.Counterexample.Apportion
import Msverify.Counterexample.VisitSplit

namespace Msverify.VisitGraph
open EmptyGraph EmptyGraph.Node C1

variable {n m : ℕ} [NeZero (3*n+m)] {u : Fin (3*n+m) → ℝ} {x : Arc n m → ℝ}

/-- No isolated-copy assumption, and no restriction on the real data. -/
theorem sufficient (hsize : n ≤ 3 ∨ m ≤ 2)
    (e : Fin (3*n+m) ≃ Index n m) (hu : ∀ j, 0 < u j)
    (hx : EquationOne tail head source (sink ∘ e) u x) :
    Good tail head source (sink ∘ e) u x :=
  good VisitSplit.solution (@Apportion.assign) hsize e hu hx

def BadSize (n m : ℕ) [NeZero (3*n+m)] : Prop :=
  ∃ (e : Fin (3*n+m) ≃ Index n m) (u : Fin (3*n+m) → ℝ) (x : Arc n m → ℝ),
    (∀ j, 0 < u j) ∧ EquationOne tail head source (sink ∘ e) u x ∧
      Fails tail head source (sink ∘ e) u x

theorem necessary (h : BadSize n m) : 4 ≤ n ∧ 3 ≤ m ∧ 15 ≤ 3*n+m := by
  obtain ⟨e,u,x,hu,hx,hfail⟩ := h
  exact failure_count VisitSplit.solution (@Apportion.assign) e hu hx hfail

theorem attained : BadSize 4 3 := by
  let d := sampleDemand (n := 4) (m := 3) EmptyVisit.Side.strictSide
  let x := sampleFlow (n := 4) (m := 3) EmptyVisit.Side.strictSide
  have h : Input d x := EmptyGraph.sharp.1
  exact ⟨labels 4 3, d ∘ labels 4 3, x, fun j => (h.bounds _).1,
    equation_iff.mpr h.flow, EmptyGraph.sharp.2.2.2⟩

theorem minimum : BadSize 4 3 ∧ ∀ (i j : ℕ) [NeZero (3*i+j)],
    BadSize i j → 4 ≤ i ∧ 3 ≤ j ∧ 15 ≤ 3*i+j :=
  ⟨attained,fun _ _ _ h => necessary h⟩

end Msverify.VisitGraph

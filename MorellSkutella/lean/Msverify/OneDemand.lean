/-
One demand, starting with the aggregate balance equation. See ../../PROBLEM.md.
-/
import Msverify.Question
import Msverify.Foundations.RealDecomposition
import Msverify.EstablishedBounds.General

namespace Msverify.C1

theorem sorted_one : SortedAt 1 := by
  intro V A fv fa ev ea tail head s t d x hdag ht hd _ hx
  obtain ⟨commodity, hdec, hsum⟩ :=
    hx.exists_pathDecomposition tail head hdag ht (fun i => (hd i).le)
  obtain ⟨p, hp⟩ :=
    EstablishedBounds.conjectureOne_k1 tail head s t d commodity hd hdec
  exact ⟨p, fun a => by rw [← hsum a]; exact hp a⟩

/-- The published question for a single demand, with no supplied paths. -/
theorem one : At 1 := at_of_sorted sorted_one

theorem no_one_counterexample : ¬ CounterexampleAt 1 :=
  fun h => (counterexampleAt_iff 1).mp h one

/-- A nonvacuous instance for every positive real demand, on one arc. -/
theorem single_arc_input (r : ℝ) (hr : 0 < r) :
    let f : Unit → Bool := fun _ => false
    let g : Unit → Bool := fun _ => true
    let t : Fin 1 → Bool := fun _ => true
    Acyclic f g ∧ Function.Injective t ∧ (∀ i, t i ≠ false) ∧
    EquationOne f g false t (fun _ => r) (fun _ => r) := by
  dsimp only
  refine ⟨(ranked_iff_acyclic _ _).mp ⟨Bool.toNat, fun _ => by change 0 < 1; decide⟩,
    fun i j _ => Subsingleton.elim i j, fun _ => by decide, ?_⟩
  refine ⟨fun _ => hr.le, ?_, ?_, ?_⟩
  · simp [div]
  · simp [div]
  · intro v hv ht
    cases v
    · exact (hv rfl).elim
    · exact (ht 0 rfl).elim

end Msverify.C1

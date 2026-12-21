import Pivot.Stability
import Pivot.Sharp

open Finset Function
open scoped Classical
noncomputable section
namespace Ferrers.Stab.Pivot

/-- Uniform examples in the one-sided class exclude every positive
exponent below four, even when the target is any ample family. -/
theorem optimal_four_iso (a c : ℝ) (ha : 0 < a) (ha' : a < 4) (hc : 0 < c) :
    ∃ t : ℕ, ∃ _ht : NeZero t,
      let k := Layer.stairs 2 t
      let o : Point (Layer.V (Fin 3) (Layer.size 2 t)) := fun _ => (0,0)
      IsometricSet (fun p => ¬array (Layer.family k) p) ∧
      0 < Hbox (Layer.law _ _) o univ (Layer.family k) ∧
      0 < Layer.quotient k o ∧ Layer.quotient k o < 1 ∧
      ∀ T, Ample univ T →
        Real.exp (-c * edits (Layer.law _ _) (Layer.family k) T ^ a) < Layer.quotient k o := by
  obtain ⟨t,ht,g,b⟩ := optimal_four a c ha ha' hc
  exact ⟨t,ht,(good_iff_isometric _).mp g,b⟩

end Ferrers.Stab.Pivot

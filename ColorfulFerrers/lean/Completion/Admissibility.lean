import Completion.Isometric
import Completion.Cycles

/-! The admissibility and ampleness characterizations in Section 11.1,
using shortest paths in the ordinary grid and actual binary boxes. -/

open Finset
namespace Ferrers.Article
open Stab Stab.Pivot Signed

variable {V : Fin 3 → Type} [∀ i, DecidableEq (V i)] (S : Rel V)

theorem admissible_iff : Good (array S) ↔ Isometric (fun x => ¬ S x) :=
  (good_iff_isometric (array S)).trans (isometric_iff (V := V) (fun x => ¬ S x)).symm

theorem ample_no_opponents (h : Good (array S)) :
    BoxTest S ↔ ∀ p q, ¬ Opp (array S) p q := by
  refine ⟨?_,fun hn => (box_test_iff S).mpr (ample_array S h hn)⟩
  intro a p q g
  obtain ⟨x,rfl⟩ := (Pivot.coords V).surjective p
  obtain ⟨y,rfl⟩ := (Pivot.coords V).surjective q
  have f := opp_failed (array S) x y g
  rw [family_array] at f
  exact (box_ample_iff x y S).mp (a _ (box_binary x y)) f

end Ferrers.Article

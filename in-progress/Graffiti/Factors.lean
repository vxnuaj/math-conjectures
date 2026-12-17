import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.GroupTheory.Solvable

namespace GraffitiCounterexample
abbrev A5 := ↥(alternatingGroup (Fin 5))
abbrev S3 := Equiv.Perm (Fin 3)
abbrev G := A5 × S3

theorem orderA : Nat.card A5 = 60 := by
  rw [nat_card_alternatingGroup, Nat.card_fin]
  decide

theorem orderS : Nat.card S3 = 6 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  decide

private theorem count (H : Type) [Group H] [Fintype H] [DecidableEq H] :
    (Finset.univ.filter (fun p : H × H => p.1 * p.2 = p.2 * p.1)).card =
      Nat.card (ConjClasses H) * Nat.card H := by
  rw [← card_comm_eq_card_conjClasses_mul_card]
  change _ = Nat.card {p : H × H // p.1 * p.2 = p.2 * p.1}
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
theorem classesA : Nat.card (ConjClasses A5) = 5 := by
  have h : (Finset.univ.filter (fun p : A5 × A5 => p.1 * p.2 = p.2 * p.1)).card = 300 := by
    decide +kernel
  rw [count, orderA] at h
  omega

theorem classesS : Nat.card (ConjClasses S3) = 3 := by
  have h : (Finset.univ.filter (fun p : S3 × S3 => p.1 * p.2 = p.2 * p.1)).card = 18 := by
    decide +kernel
  rw [count, orderS] at h
  omega

theorem centerS : Subgroup.center S3 = ⊥ := by
  have h : ∀ x : S3, (∀ y : S3, y * x = x * y) → x = 1 := by decide +kernel
  exact bot_unique fun x hx => Subgroup.mem_bot.mpr (h x (Subgroup.mem_center_iff.mp hx))

end GraffitiCounterexample

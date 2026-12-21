import Signed.Product
import Signed.Pairs

/-! The containment theorem with literal shattering and integral reduced homology. -/

noncomputable section
open Finset
open scoped Classical
namespace Ferrers.Signed

variable {I : Type} [Fintype I] [DecidableEq I] [Nontrivial I] {V : I → Type}
  [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] [∀ i, Nonempty (V i)]
  (e : I ≃ Fin (Fintype.card I)) (w : ∀ i, V i → ℝ)
  (hw : ∀ i a, 0 < w i a) (F : Finset (Point V))

/-- Containment, including the zero case. -/
theorem main :
    let h := ridgeProduct (normal w hw) F
    0 < tau e w univ ∧ tau e w F / tau e w univ ≤ h ∧
      (tau e w F / tau e w univ = h ↔ h = 0 ∨ BoxTest (fun x => x ∉ F)) := by
  rw [box_test_iff]
  exact ferrers e w hw F

/-- The same equality test on the allowed family. -/
theorem equality_allowed :
    let h := ridgeProduct (normal w hw) F
    tau e w F / tau e w univ = h ↔ h = 0 ∨ BoxTest (fun x => x ∈ F) := by
  rw [← box_test_not_iff]
  exact (main e w hw F).2.2

/-- Gap from any failed binary restriction, omitting the fixed axes from the price. -/
theorem box_gap (x y : Point V) (hp : 0 < ridgeProduct (normal w hw) F)
    (hb : ¬BoxAmple (box x y) (fun z => z ∉ F)) :
    tau e w F / tau e w univ / ridgeProduct (normal w hw) F ≤
      1 - ∏ i ∈ free (box x y), (normal w hw).odds i (x i) (y i) := by
  rw [ridgeProduct_eq _ x] at hp ⊢
  rw [tau_ratio,← price_eq]
  rw [box_ample_iff,not_not] at hb
  exact witness_gap w hw x x y _ hp (failed_not_pass x y _ hb)

end Ferrers.Signed

import Signed.Complex
import Signed.Next
import Ferrers.Index

/-!
# The unsigned lattice quotient computes reduced homology

The comparison holds for all top families. Finiteness is proved for
trees before using the order of the homology group in the enumeration.
-/

noncomputable section
open Finset
open scoped Classical
namespace Ferrers.Signed

variable {I : Type} [Fintype I] [DecidableEq I] [Nontrivial I] {V : I → Type}
  [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] [∀ i, Nonempty (V i)]
  (e : I ≃ Fin (Fintype.card I)) (T : Finset (Point V))

def selectedSpan := Submodule.span ℤ (Ferrers.col ℤ '' (T : Set (Point V)))

omit [Nontrivial I] [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)] in
theorem selected_le : selectedSpan T ≤ lattice V :=
  Submodule.span_mono (Set.image_subset_range _ _)

/-- The quotient of the full integral lattice by the selected integral span. -/
abbrev LatticeQuotient := (lattice V) ⧸ (selectedSpan T).comap (lattice V).subtype

theorem cycles_map :
    (cycles e T).map (toUnsigned e ℤ T).toLinearMap = lattice V := by
  ext z
  rw [Submodule.mem_map_equiv,cycles,cycle_iff]
  exact (cycle_lattice (Classical.arbitrary (Point V)) z).symm

theorem boundaries_map :
    (boundaries e T).map (toUnsigned e ℤ T).toLinearMap = selectedSpan T :=
  top_range e ℤ T

theorem exact_complete :
    boundaries e (univ : Finset (Point V)) = cycles e (univ : Finset (Point V)) := by
  apply Submodule.map_injective_of_injective (f := (toUnsigned e ℤ univ).toLinearMap)
    (toUnsigned e ℤ univ).injective
  rw [boundaries_map,cycles_map,selectedSpan,coe_univ,Set.image_univ,lattice]

def cycleEquiv : cycles e T ≃ₗ[ℤ] lattice V :=
  (toUnsigned e ℤ T).ofSubmodules _ _ (cycles_map e T)

theorem cycleEquiv_map :
    ((boundaries e T).comap (cycles e T).subtype).map (cycleEquiv e T).toLinearMap =
    (selectedSpan T).comap (lattice V).subtype := by
  ext z
  rw [Submodule.mem_map_equiv, Submodule.mem_comap, Submodule.mem_comap,
    ← boundaries_map e T, Submodule.mem_map_equiv]
  change ((cycleEquiv e T).symm z).val ∈ boundaries e T ↔ _
  rw [cycleEquiv, LinearEquiv.ofSubmodules_symm_apply]
  rfl

/-- The isomorphism induced on quotients by the signed ridge coordinate change. -/
def homologyEquiv : Homology e T ≃ₗ[ℤ] LatticeQuotient T :=
  (homologyQuotient e T).trans
    (Submodule.Quotient.equiv _ _ (cycleEquiv e T) (cycleEquiv_map e T))

/-- This identity uses the `Nat.card` convention for infinite groups.
The tree case has nonzero index and finite homology. -/
theorem order_eq_index : Nat.card (Homology e T) = Ferrers.index T :=
  Nat.card_congr (homologyEquiv e T).toEquiv

theorem index_ne_zero (h : SpanningTree e T) : Ferrers.index T ≠ 0 := by
  have ht := (tree_iff e T).mp h
  let b := Module.Free.chooseBasis ℤ (lattice V)
  let a : Module.Free.ChooseBasisIndex ℤ (lattice V) ≃ T :=
    Fintype.equivOfCardEq (by rw [Fintype.card_coe,size_tree b ht])
  have hd : ((squareCols b a).det : ℝ) ≠ 0 := by
    exact_mod_cast (Ferrers.tree_iff b a).mp ht
  have hi := index_sq b a ht
  intro hz
  rw [hz,Nat.cast_zero,zero_pow (by decide : 2 ≠ 0)] at hi
  exact pow_ne_zero 2 hd hi.symm

theorem homology_finite (h : SpanningTree e T) : Finite (Homology e T) :=
  Nat.finite_of_card_ne_zero (by rw [order_eq_index]; exact index_ne_zero e T h)

end Ferrers.Signed

import Enumeration.Basis

/-!
# Dimensions and multiplicities

The products over the other axes count completions of a label. We need
these counts both on the entire grid and on the product of the reduced
alphabets, which can be empty.
-/

open Matrix Finset Module
open scoped Classical
noncomputable section
namespace Ferrers.Enumeration
variable {I : Type} [Fintype I] [DecidableEq I] {V : I → Type}
  [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] (o : Point V)

theorem prod_others {M : Type} [CommMonoid M] (i : I) (f : I → M) :
    (∏ j : {j // j ≠ i}, f j.val) = ∏ j ∈ univ.erase i, f j :=
  (prod_subtype _ (fun _ => by simp) f).symm

theorem prod_split {M : Type} [CommMonoid M] (i : I) (f : I → M) :
    (∏ j, f j) = f i * ∏ j : {j // j ≠ i}, f j.val := by
  rw [prod_others, mul_prod_erase _ _ (mem_univ i)]

omit [∀ i, DecidableEq (V i)] in
theorem coordinate_prod (i : I) (f : V i → ℝ) :
    (∏ x : Point V, f (x i)) =
      (∏ a, f a) ^ (∏ j ∈ univ.erase i, Fintype.card (V j)) := by
  let e := Equiv.piSplitAt i V
  have eval (z : V i × ((j : {j // j ≠ i}) → V j.val)) :
      e.symm z i = z.1 := congrArg Prod.fst (e.apply_symm_apply z)
  rw [← e.symm.prod_comp, Fintype.prod_prod_type]
  simp only [eval, prod_const, card_univ, Fintype.card_pi, prod_pow]
  rw [prod_others i (fun j => Fintype.card (V j))]

abbrev Other (i : I) := {a : V i // a ≠ o i}

omit [Fintype I] [DecidableEq I] in
theorem other_card (i : I) :
    Fintype.card (Other o i) = Fintype.card (V i) - 1 := by
  rw [Fintype.card_subtype_compl (fun a => a = o i), Fintype.card_subtype_eq]

def interiorEquiv : Point (Other o) ≃ univ.filter (interior o) where
  toFun y := ⟨fun i => (y i).val, mem_filter.mpr ⟨mem_univ _, fun i => (y i).property⟩⟩
  invFun x i := ⟨x.val i, (mem_filter.mp x.property).2 i⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem interior_card :
    (univ.filter (interior o)).card = ∏ i, (Fintype.card (V i) - 1) := by
  rw [← Fintype.card_coe, ← Fintype.card_congr (interiorEquiv o), Fintype.card_pi]
  exact prod_congr rfl fun i _ => other_card o i

theorem shell_card :
    (shell o).card = Fintype.card (Point V) - ∏ i, (Fintype.card (V i) - 1) := by
  have h := card_filter_add_card_filter_not (s := univ) (interior o)
  rw [interior_card, card_univ] at h
  unfold shell
  exact Nat.eq_sub_of_add_eq (by simpa [add_comm] using h)

include o in
theorem boundary_rank :
    finrank ℚ (Submodule.span ℚ (Set.range (Ferrers.col (V := V) ℚ))) =
      Fintype.card (Point V) - ∏ i, (Fintype.card (V i) - 1) := by
  let b := Module.Free.chooseBasis ℤ (lattice V)
  rw [full_rank b, ← size_tree b (shell_tree o), shell_card]

theorem interior_coordinate (i : I) (f : V i → ℝ) :
    (∏ x ∈ univ.filter (interior o), f (x i)) =
      (∏ a : Other o i, f a.val) ^ (∏ j ∈ univ.erase i, (Fintype.card (V j) - 1)) := by
  erw [← prod_finset_coe (fun x : Point V => f (x i)) (univ.filter (interior o)),
    ← (interiorEquiv o).prod_comp (fun x => f (x.val i))]
  change (∏ x : Point (Other o), f (x i).val) = _
  rw [coordinate_prod (V := Other o) i (fun a => f a.val)]
  simp only [other_card]

/-- Each distinguished label occurs once for every completion. For any
other label we must subtract the completions avoiding all distinguished
labels. Reorganize so that the excess multiplicity is a separate factor. -/
theorem shell_coordinate (i : I) (f : V i → ℝ) (hf : ∀ a, 0 < f a) :
    (∏ x ∈ shell o, f (x i)) =
      f (o i) ^ (∏ j ∈ univ.erase i, (Fintype.card (V j) - 1)) *
      (∏ a, f a) ^ ((∏ j ∈ univ.erase i, Fintype.card (V j)) -
        ∏ j ∈ univ.erase i, (Fintype.card (V j) - 1)) := by
  have h : (∏ j ∈ univ.erase i, (Fintype.card (V j) - 1)) ≤
      ∏ j ∈ univ.erase i, Fintype.card (V j) :=
    prod_le_prod' fun _ _ => Nat.sub_le _ _
  have fac : (∏ a : Other o i, f a.val) * f (o i) = ∏ a, f a := by
    rw [prod_others (o i), prod_erase_mul _ _ (mem_univ _)]
  apply mul_left_cancel₀ (show (∏ x ∈ univ.filter (interior o), f (x i)) ≠ 0 from
    (prod_pos fun _ _ => hf _).ne')
  unfold shell
  rw [prod_filter_mul_prod_filter_not, coordinate_prod i f, interior_coordinate o i f,
    ← mul_assoc, ← mul_pow, fac, ← pow_add, Nat.add_sub_of_le h]

end Ferrers.Enumeration

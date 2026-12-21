import Ferrers.Coordinates
open Matrix Module Finset
noncomputable section
namespace Ferrers
variable {I : Type} [Fintype I] [DecidableEq I] {V : I → Type}
 [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
 {R : Type} [Fintype R] [DecidableEq R] (b : Basis R ℤ (lattice V))

include b
theorem full_rank :
    finrank ℚ (Submodule.span ℚ (Set.range (Ferrers.col (V := V) ℚ))) = Fintype.card R := by
  rw [rational_span b]
  exact finrank_span_eq_card (mulVec_injective_iff.mp (cast_inj ℚ _ (incl_indep b)))

theorem size_tree {T : Finset (Point V)} (h : Tree T) : T.card = Fintype.card R := by
  have sz := finrank_span_eq_card h.1
  have eq := h.2
  rw [Set.image_eq_range] at eq
  erw [eq, full_rank b,Fintype.card_coe] at sz
  exact sz.symm

def squareCols {T : Finset (Point V)} (e : R ≃ T) :=
  (coords b).submatrix id (fun j => (e j).val)

theorem tree_iff {T : Finset (Point V)} (e : R ≃ T) :
    Tree T ↔ (squareCols b e).det ≠ 0 := by
  let A := realify ℚ (squareCols b e)
  let U := realify ℚ (inclusion b)
  have inj : Function.Injective U.mulVec := cast_inj ℚ _ (incl_indep b)
  have eq : U * A = (boundary V ℚ).submatrix id (fun j => (e j).val) :=
    congrArg (fun M : Matrix (Ridge V) (Point V) ℚ =>
      M.submatrix id (fun j => (e j).val)) (reassemble b ℚ)
  have iff : LinearIndependent ℚ (fun x : T => Ferrers.col ℚ x.val) ↔ (squareCols b e).det ≠ 0 := by
    rw [← linearIndependent_equiv e]
    change LinearIndependent ℚ ((boundary V ℚ).submatrix id (fun j => (e j).val)).col ↔ _
    rw [← eq, ← mulVec_injective_iff]
    have ih : Function.Injective (U * A).mulVec ↔ Function.Injective A.mulVec := by
      constructor
      · intro h x y he
        apply h
        rw [← mulVec_mulVec,← mulVec_mulVec,he]
      · intro h x y he
        rw [← mulVec_mulVec,← mulVec_mulVec] at he
        exact h (inj he)
    rw [ih,mulVec_injective_iff_isUnit,isUnit_iff_isUnit_det,isUnit_iff_ne_zero]
    unfold A
    rw [det_cast]
    norm_cast
  refine ⟨fun h => iff.mp h.1, fun h => ⟨iff.mpr h,?_⟩⟩
  rw [Set.image_eq_range]
  refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_mono ?_) ?_
  · rintro _ ⟨x,rfl⟩
    exact Set.mem_range_self x.val
  · erw [full_rank b,finrank_span_eq_card (iff.mpr h)]
    exact Fintype.card_congr e.symm

theorem index_sq {T : Finset (Point V)} (e : R ≃ T) (h : Tree T) :
    (index T : ℝ)^2 = ((squareCols b e).det : ℝ)^2 := by
  let v : R → Ridge V → ℤ := fun j => Ferrers.col ℤ (e j).val
  have he : Set.range v = Ferrers.col ℤ '' (T : Set (Point V)) := by
    rw [Set.image_eq_range]
    exact e.surjective.range_comp (fun x : T => Ferrers.col ℤ x.val)
  have li : LinearIndependent ℤ v := by
    have ha := mulVec_injective_iff.mpr
      (linearIndependent_cols_of_det_ne_zero ((tree_iff b e).mp h))
    have hu := mulVec_injective_iff.mpr (incl_indep b)
    have eq : inclusion b * squareCols b e = (boundary V ℤ).submatrix id (fun j => (e j).val) :=
      congrArg (fun M : Matrix (Ridge V) (Point V) ℤ =>
        M.submatrix id (fun j => (e j).val)) (decompose b)
    change LinearIndependent ℤ ((boundary V ℤ).submatrix id (fun j => (e j).val)).col
    rw [← eq, ← mulVec_injective_iff]
    intro x y hx
    rw [← mulVec_mulVec,← mulVec_mulVec] at hx
    exact ha (hu hx)
  have le : Submodule.span ℤ (Set.range v) ≤ lattice V := by
    apply Submodule.span_mono
    rintro _ ⟨j,rfl⟩
    exact Set.mem_range_self (e j).val
  let z := Basis.span li
  have idx := AddSubgroup.relIndex_eq_natAbs_det
    (Submodule.span ℤ (Set.range v)).toAddSubgroup (lattice V).toAddSubgroup le z b
  unfold index
  erw [← he, idx, Basis.det_apply]
  have hm : b.toMatrix (fun i => ⟨(z i).val,le (z i).property⟩) = squareCols b e := by
    ext i j
    simp [z,Basis.span_apply,squareCols,coords,generator,Basis.toMatrix_apply,v]
  erw [hm]
  rw [show ((squareCols b e).det.natAbs : ℝ) = |((squareCols b e).det : ℝ)| by norm_cast; simp, sq_abs]
end Ferrers

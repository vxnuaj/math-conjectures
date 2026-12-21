import Signed.Boxes

/-! The strict cube determinant bound is attained by every antipodal pair. -/

noncomputable section
open Finset Function Matrix
open scoped Classical
namespace Ferrers.Signed

variable {I : Type} [Fintype I] [DecidableEq I] [Nontrivial I]
  (q : I → ℝ) (x y : I → Bool) (h : ∀ i, x i ≠ y i)
include h

theorem antipodes_no_edge (i : I) : edgeCount {x,y} i = 0 := by
  obtain ⟨j,hj⟩ := exists_ne i
  unfold edgeCount
  rw [card_eq_zero,filter_eq_empty_iff]
  intro z _
  simp only [mem_insert,mem_singleton]
  rintro ⟨hx | hx, hy | hy⟩
  · have := congrFun (hx.trans hy.symm) i
    simp at this
  · apply h j
    rw [← hx,← hy,update_of_ne hj,update_of_ne hj]
  · apply h j
    rw [← hx,← hy,update_of_ne hj,update_of_ne hj]
  · have := congrFun (hx.trans hy.symm) i
    simp at this

theorem antipodes_edges : edgeProd q {x,y} = 1 := by
  simp [edgeProd,antipodes_no_edge x y h]

omit [Nontrivial I] [DecidableEq I] in
theorem antipodes_det [Nonempty I] :
    (cubeMat q {x,y}).det = 1 - ∏ i, q i ^ 2 := by
  have ne : x ≠ y := fun he => h (Classical.arbitrary I) (congrFun he _)
  let X : Fin 2 → ↥({x,y} : Finset (I → Bool)) :=
    ![⟨x,by simp⟩,⟨y,by simp⟩]
  have hb : Bijective X := by
    constructor
    · intro i j hij
      have hv := congrArg Subtype.val hij
      fin_cases i <;> fin_cases j <;> simp [X,ne,Ne.symm ne] at hv ⊢
    · rintro ⟨z,hz⟩
      simp only [mem_insert,mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
  rw [← det_submatrix_equiv_self (Equiv.ofBijective X hb),det_fin_two]
  change (cubeMat q {x,y}) (X 0) (X 0) * (cubeMat q {x,y}) (X 1) (X 1) -
    (cubeMat q {x,y}) (X 0) (X 1) * (cubeMat q {x,y}) (X 1) (X 0) = _
  simp [X,cubeMat,h,fun i => Ne.symm (h i),prod_mul_distrib,sq]

theorem cube_attainment (hq : ∀ i, 0 < q i ∧ q i < 1) :
    let C := ({x,y} : Finset (I → Bool))
    edgeProd q C = 1 ∧ (cubeMat q C).det < edgeProd q C ∧
      (cubeMat q C).det = (1 - ∏ i, q i ^ 2) * edgeProd q C ∧
      ¬Stab.globalTest (fun z => z ∈ C) := by
  intro C
  have ht : (cubeMat q C).det < edgeProd q C := by
    rw [antipodes_edges q x y h,antipodes_det q x y h]
    exact sub_lt_self _ (prod_pos fun i _ => pow_pos (hq i).1 _)
  refine ⟨antipodes_edges q x y h,ht,?_,fun hg => ht.ne ((Stab.cube_global q hq C).mpr hg)⟩
  rw [antipodes_edges q x y h,mul_one]
  exact antipodes_det q x y h

end Ferrers.Signed

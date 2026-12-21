import RankEntropy
noncomputable section
open Matrix Finset
open scoped Matrix
namespace Mass
variable {n r : ℕ}

/-- Full real row rank. The maximal minors are taken with injective column choices. -/
structure UnimodularRows (A : Mat r n) : Prop where
  full : (liftA A).rank = r
  minor : ∀ f : Fin r → Fin n, Function.Injective f →
    (A.submatrix id f).det ∈ Set.range SignType.cast

namespace UnimodularRows
variable {A : Mat r n}

theorem all (h : UnimodularRows A) (f : Fin r → Fin n) :
    (A.submatrix id f).det ∈ Set.range SignType.cast := by
  by_cases e : Function.Injective f
  · exact h.minor f e
  obtain ⟨i,j,v,ne⟩ := Function.not_injective_iff.mp e
  exact ⟨0,by rw [det_zero_of_column_eq ne (by simp [v]),SignType.coe_zero]⟩

theorem unit (h : UnimodularRows A) {f : Fin r → Fin n}
    (nz : (A.submatrix id f).det ≠ 0) : IsUnit (A.submatrix id f).det := by
  obtain ⟨s,e⟩ := h.all f
  rw [← e] at nz ⊢
  clear e
  cases s <;> simp_all

theorem basis (h : UnimodularRows A) :
    ∃ f : Fin r → Fin n, IsUnit (A.submatrix id f).det := by
  classical
  obtain ⟨s,sub,sp,li⟩ := exists_linearIndependent ℝ (Set.range (liftA A).col)
  have hs : s.Finite := (Set.finite_range _).subset sub
  letI := hs.fintype
  have e : Fintype.card s = r := by
    refine Eq.trans ?_ h.full
    rw [rank_eq_finrank_span_cols,← sp,← finrank_span_eq_card li,Subtype.range_coe]
  let g := Fintype.equivFinOfCardEq e
  choose ix hix using fun v : s => Set.mem_range.mp (sub v.property)
  let f := ix ∘ g.symm
  have eq : ((liftA A).submatrix id f).col = Subtype.val ∘ g.symm := by
    funext j
    exact hix (g.symm j)
  have L : LinearIndependent ℝ ((liftA A).submatrix id f).col := by
    rw [eq]
    exact li.comp _ g.symm.injective
  refine ⟨f,h.unit ?_⟩
  have v := ((Matrix.isUnit_iff_isUnit_det _).mp (linearIndependent_cols_iff_isUnit.mp L)).ne_zero
  rw [← castMinor] at v
  exact_mod_cast v

/-- Complete an arbitrary minor by adjoining the unused columns of a unit basis.
Column repetitions in the completion are allowed. -/
theorem complete {M : Mat r n} {u : Fin r → Fin n}
    (eq : M.submatrix id u = 1)
    (h : ∀ f : Fin r → Fin n, (M.submatrix id f).det ∈ Set.range SignType.cast) :
    M.IsTotallyUnimodular := by
  classical
  intro k a d hi _
  let R := {i : Fin r // i ∉ Set.range a}
  let e : Fin k ⊕ R ≃ Fin r :=
    (Equiv.sumCongr (Equiv.ofInjective a hi) (Equiv.refl R)).trans
      (Equiv.sumCompl (fun i => i ∈ Set.range a))
  let f : Fin k ⊕ R → Fin n := Sum.elim d (fun i => u i.val)
  let p := f ∘ e.symm
  have v (i j : Fin r) : M i (u j) = if i=j then 1 else 0 :=
    (congrFun (congrFun eq i) j).trans Matrix.one_apply
  have q (x) : p (e x) = f x := by simp [p]
  have block : (M.submatrix id p).submatrix e e =
      fromBlocks (M.submatrix a d) 0 (M.submatrix (fun i : R => i.val) d) 1 := by
    ext x y
    simp only [submatrix_apply,id_eq,q]
    rcases x with i|i <;> rcases y with j|j
    · rfl
    · have ne : a i ≠ j.val := fun h => j.property ⟨i,h⟩
      change M (a i) (u j.val) = 0
      rw [v,if_neg ne]
    · rfl
    · change M i.val (u j.val) = (1 : Matrix R R ℤ) i j
      simp only [v,Matrix.one_apply,Subtype.val_inj]
  have s := h p
  rw [← det_submatrix_equiv_self e,block,det_fromBlocks_zero₁₂,det_one,mul_one] at s
  exact s

end UnimodularRows
end Mass

import MarginMatrix
noncomputable section
open Finset Matrix Real
open scoped Matrix
namespace Mass.Tables
variable {h m : ℕ}

theorem transposeEntry (x : Fin (h+m) → ℝ) (i : Fin h) (j : Fin m) :
    (x ᵥ* liftA (marginMatrix h m)) (cell i j) =
      x (Fin.castAdd m i) + x (Fin.natAdd h j) := by
  rw [vecMul,dotProduct,← finSumFinEquiv.sum_comp,Fintype.sum_sum_type]
  simp [liftA,rowEntry,colEntry,mul_ite]

def relation (h m : ℕ) : Fin (h+m) → ℝ := Fin.addCases (fun _ => 1) (fun _ => -1)

theorem marginRelations (hp : 0 < h) (mp : 0 < m) :
    LinearMap.ker ((liftA (marginMatrix h m))ᵀ.mulVecLin) =
      Submodule.span ℝ {relation h m} := by
  let i0 : Fin h := ⟨0,hp⟩
  let j0 : Fin m := ⟨0,mp⟩
  ext x
  rw [LinearMap.mem_ker,Submodule.mem_span_singleton]
  change (liftA (marginMatrix h m))ᵀ *ᵥ x = 0 ↔ _
  rw [mulVec_transpose]
  constructor
  · intro e
    have f (i : Fin h) (j : Fin m) : x (Fin.castAdd m i) + x (Fin.natAdd h j) = 0 := by
      rw [← transposeEntry,e]; rfl
    refine ⟨x (Fin.castAdd m i0),?_⟩
    ext k
    cases k using Fin.addCases with
    | left i =>
      simp [relation]
      linarith [f i j0,f i0 j0]
    | right j =>
      simp [relation]
      linarith [f i0 j]
  rintro ⟨a,rfl⟩
  apply gridExt
  intro i j
  rw [transposeEntry]
  simp [relation]

theorem marginRank (hp : 0 < h) (mp : 0 < m) :
    (liftA (marginMatrix h m)).rank = h+m-1 := by
  have e := LinearMap.finrank_range_add_finrank_ker ((liftA (marginMatrix h m))ᵀ.mulVecLin)
  have ne : relation h m ≠ 0 := by
    intro h0
    have a := congrFun h0 (Fin.castAdd m (⟨0,hp⟩ : Fin h))
    rw [relation,Fin.addCases_left,Pi.zero_apply] at a
    exact one_ne_zero a
  rw [marginRelations hp mp,finrank_span_singleton ne,Module.finrank_pi,Fintype.card_fin] at e
  rw [← rank_transpose,rank]
  omega
end Mass.Tables

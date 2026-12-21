import MovingMatrix
/-! Copying a cut with either sign incurs no additional degree cost. -/
noncomputable section
open Finset Matrix Real
open scoped Matrix
namespace Mass.Moving
open Laminar Hierarchy
variable {n r : ℕ} {A : Mat r n}
variable {I K : Type} [DecidableEq I] [Fintype I] [DecidableEq K] [Fintype K]
  {tag : I → K} {s : Fin n → Finset I} {d : Fin n → Bool}

def signs (d : Fin n → Bool) := pack d d (fun i => !(d i))

omit [DecidableEq I] [Fintype I] in
theorem packedMoves (s : Fin n → Finset I) (d : Fin n → Bool) (y : I → ℤ) :
    moves (pack s s s) (signs d) y =
      pack (moves s d y) (moves s d y) (-moves s d y) := by
  apply packExt
  · funext i
    simp only [val,moves,pack,signs,Fin.addCases_left]
  · funext i
    simp only [low,moves,pack,signs,Fin.addCases_right,Fin.addCases_left]
  funext i
  simp only [high,moves,pack,signs,Fin.addCases_right,Pi.neg_apply]
  cases h : d i <;> simp [orient]

omit [DecidableEq I] [Fintype I] in
theorem packedNested (m : nested s) : nested (pack s s s) := by
  have e (i : Fin (width n n)) : ∃ j, pack s s s i = s j := by
    cases i using Fin.addCases with
    | left j => exact ⟨j,congrFun (valPack s s s) j⟩
    | right j =>
      cases j using Fin.addCases with
      | left k => exact ⟨k,congrFun (lowPack s s s) k⟩
      | right k => exact ⟨k,congrFun (highPack s s s) k⟩
  intro i j
  obtain ⟨i',hi⟩ := e i
  obtain ⟨j',hj⟩ := e j
  rw [hi,hj]
  exact m i' j'

def extend (M : Model A tag) : Model (matrix A) tag where
  back := Moving.back M.back
  sets := pack M.sets M.sets M.sets
  flip := signs M.flip
  lam := packedNested M.lam
  inner y h := by
    rw [packedMoves,equations,valPack,lowPack,highPack,M.inner y h,
      sub_self,add_neg_cancel,packZero]
  inj y hy z hz h := by
    apply M.inj _ hy _ hz
    rw [packedMoves,packedMoves] at h
    exact (valPack _ _ _).symm.trans ((congrArg val h).trans (valPack _ _ _))
  full w := by
    obtain ⟨y,hy,e⟩ := M.full (val w)
    refine ⟨y,hy,?_⟩
    rw [backApply,equations,valPack,lowPack,highPack,packedMoves,lift,packAdd,← e]
    conv_lhs => rw [← repack w]
    generalize (M.back *ᵥ (A *ᵥ val w)) = z at e ⊢
    congr 1
    · rw [e]; abel
    rw [e]; abel

end Mass.Moving

import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.SchurComplement

noncomputable section
open Matrix Finset
namespace Ferrers

/-- Removing the first row and column costs at most its diagonal entry. -/
theorem peel {n : ℕ} (M : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (h : M.PosSemidef) :
    M.det ≤ M 0 0 * (M.submatrix Fin.succ Fin.succ).det := by
  by_cases z : M.det = 0
  · rw [z]
    exact mul_nonneg h.diag_nonneg (h.submatrix _).det_nonneg
  let D := M.submatrix Fin.succ Fin.succ
  have hd : D.PosDef := (h.posDef_iff_det_ne_zero.mpr z).submatrix (Fin.succ_injective _)
  let A := M.submatrix (fun _ : Unit => 0) (fun _ : Unit => 0)
  let B := M.submatrix (fun _ : Unit => 0) Fin.succ
  let e : Unit ⊕ Fin n ≃ Fin (n+1) :=
    { toFun := Sum.elim (fun _ => 0) Fin.succ
      invFun := Fin.cases (.inl ()) Sum.inr
      left_inv := by rintro (⟨⟩|i) <;> simp
      right_inv := by intro i; cases i using Fin.cases <;> simp }
  have eq : M.submatrix e e = fromBlocks A B Bᴴ D := by
    ext i j
    cases i <;> cases j <;> first | rfl | exact (h.isHermitian.apply _ _).symm
  letI := hd.isUnit.invertible
  rw [← det_submatrix_equiv_self e M, eq, det_fromBlocks₂₂, invOf_eq_nonsing_inv,
    det_unique (A - B * D⁻¹ * Bᴴ), Matrix.sub_apply, mul_comm]
  exact mul_le_mul_of_nonneg_right (sub_le_self _
    (hd.inv.posSemidef.mul_mul_conjTranspose_same B).diag_nonneg) hd.det_pos.le

theorem rankOnePSD {J : Type} [Fintype J] [DecidableEq J] (u : J → ℝ)
    (h : ∑ j, u j ^ 2 ≤ 1) : (1 - vecMulVec u u : Matrix J J ℝ).PosSemidef := by
  refine .of_dotProduct_mulVec_nonneg ?_ ?_
  · ext i j
    simp [one_apply, eq_comm, vecMulVec_apply, mul_comm]
  intro x
  rw [star_trivial, sub_mulVec, one_mulVec, vecMulVec_mulVec, dotProduct_sub,
      dotProduct_smul, dotProduct_comm x u, sub_nonneg]
  change (u ⬝ᵥ x) * (u ⬝ᵥ x) ≤ x ⬝ᵥ x
  rw [← sq]
  exact (sum_mul_sq_le_sq_mul_sq univ u x).trans (by
    simpa [dotProduct, sq] using mul_le_mul_of_nonneg_right h
      (show 0 ≤ ∑ j, x j ^ 2 from sum_nonneg fun _ _ => sq_nonneg _))

variable {I : Type} {V : I → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
abbrev Point (V : I → Type) := (i : I) → V i

structure Law (V : I → Type) [∀ i, Fintype (V i)] where
  p : (i : I) → V i → ℝ
  pos : ∀ i a, 0 < p i a
  total : ∀ i, ∑ a, p i a ≤ 1

namespace Law
variable (w : Law V)
def entry (i : I) (a b : V i) : ℝ :=
  (if a = b then 1 else 0) - Real.sqrt (w.p i a) * Real.sqrt (w.p i b)

@[simp] theorem self_entry (i : I) (a : V i) : w.entry i a a = 1 - w.p i a := by
  simp [entry, ← sq, Real.sq_sqrt (w.pos i a).le]

theorem entry_psd (i : I) : (Matrix.of (w.entry i)).PosSemidef := by
  let u := fun a => Real.sqrt (w.p i a)
  have h : ∑ a, u a ^ 2 ≤ 1 := by
    simp only [u, Real.sq_sqrt (w.pos i _).le]
    exact w.total i
  convert rankOnePSD u h using 1
  ext a b
  simp [entry, one_apply, vecMulVec_apply, u]

variable {J : Type}
def gram (s : Finset I) (x : J → Point V) : Matrix J J ℝ :=
  Matrix.of fun a b => ∏ i ∈ s, w.entry i (x a i) (x b i)

theorem gram_psd (s : Finset I) (x : J → Point V) : (w.gram s x).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    convert (Matrix.PosSemidef.one (n := Unit) (R := ℝ)).submatrix (fun _ : J => ()) using 1
    ext; simp [gram]
  | @insert i s hi ih =>
    have hh := ((w.entry_psd i).submatrix (fun j => x j i)).hadamard ih
    apply Eq.mp _ hh
    congr 1
    ext; simp [gram, prod_insert hi]

theorem diagonal (s : Finset I) (x : J → Point V) (j : J) :
    w.gram s x j j = ∏ i ∈ s, (1 - w.p i (x j i)) := by simp [gram]

end Law
end Ferrers

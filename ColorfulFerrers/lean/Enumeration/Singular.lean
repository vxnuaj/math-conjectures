import Enumeration.Frame

/-!
# Spectral identities for a pair of slices

Use the singular values of the cross matrix with multiplicities and
include any zero values on the column side. A zero contributes a factor
one to every product.
-/

open Matrix Finset
noncomputable section
namespace Ferrers.Enumeration

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X]

/-- Square roots of the eigenvalues of the column Gram matrix. -/
def singular (C : Matrix Y X ℝ) (i : X) : ℝ :=
  Real.sqrt ((posSemidef_conjTranspose_mul_self C).isHermitian.eigenvalues i)

theorem singular_sq (C : Matrix Y X ℝ) (i : X) :
    singular C i ^ 2 = (posSemidef_conjTranspose_mul_self C).isHermitian.eigenvalues i :=
  Real.sq_sqrt ((posSemidef_conjTranspose_mul_self C).eigenvalues_nonneg i)

theorem singular_trace (C : Matrix Y X ℝ) :
    (Cᴴ * C).trace = ∑ i, singular C i ^ 2 := by
  rw [(posSemidef_conjTranspose_mul_self C).isHermitian.trace_eq_sum_eigenvalues]
  simp only [singular_sq]
  rfl

theorem singular_det (C : Matrix Y X ℝ) (s : ℝ) :
    (1 - s • (Cᴴ * C)).det = ∏ i, (1 - s * singular C i ^ 2) := by
  let h := (posSemidef_conjTranspose_mul_self C).isHermitian
  let U := h.eigenvectorUnitary
  let f := Unitary.conjStarAlgAut ℝ (Matrix X X ℝ) U
  have hd : Cᴴ * C = f (diagonal h.eigenvalues) := h.spectral_theorem
  have e : f.symm (1 - s • (Cᴴ * C)) = diagonal fun i => 1 - s * singular C i ^ 2 := by
    rw [map_sub, map_one, map_smul, hd, f.symm_apply_apply, ← diagonal_smul,
      ← diagonal_one, diagonal_sub]
    simp only [singular_sq]
    rfl
  rw [← det_diagonal, ← e]
  unfold f
  rw [Unitary.conjStarAlgAut_symm_apply, det_mul, det_mul, mul_right_comm,
    ← det_mul, U.property.1, det_one, one_mul]

theorem singular_bounds (C : Matrix Y X ℝ) (hc : (1 - Cᴴ * C).PosSemidef) (i : X) :
    0 ≤ singular C i ∧ singular C i ≤ 1 := by
  let h := (posSemidef_conjTranspose_mul_self C).isHermitian
  let U := h.eigenvectorUnitary
  let f := Unitary.conjStarAlgAut ℝ (Matrix X X ℝ) U
  have hd : Cᴴ * C = f (diagonal h.eigenvalues) := h.spectral_theorem
  have he : (f.symm (1 - Cᴴ * C)).PosSemidef := hc.conjTranspose_mul_mul_same U.val
  rw [map_sub, map_one, hd, f.symm_apply_apply, ← diagonal_one, diagonal_sub,
    posSemidef_diagonal_iff] at he
  exact ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.mpr (sub_nonneg.mp (he i))⟩

variable (W : Matrix X X ℝ) (A B : Finset X) (ha : Free W A) (hb : Free W B)

theorem overlap_singular (s : ℝ) :
    (1 - s • overlap W A B).det =
      ∏ i, (1 - s * singular (cross W A B ha hb) i ^ 2) := by
  rw [cross_det W A B ha hb, singular_det]

/-- Both equalities in the volume quotient formula, even for a dependent union. -/
theorem cross_identity :
    let C := cross W A B ha hb
    vol W (A ∪ B) * vol W (A ∩ B) / (vol W A * vol W B) = (1 - Cᴴ * C).det ∧
      (1 - Cᴴ * C).det = ∏ i, (1 - singular C i ^ 2) := by
  dsimp only
  constructor
  · have h := cross_det W A B ha hb 1
    simp only [one_smul] at h
    rw [← h, ← overlap_eq W ha hb]
    exact mul_div_cancel_left₀ _ (mul_pos (PosDef.det_pos ha) (PosDef.det_pos hb)).ne'
  · simpa only [one_smul, one_mul] using singular_det (cross W A B ha hb) 1

theorem cross_excess :
    let C := cross W A B ha hb
    (∀ i, 0 ≤ singular C i ∧ singular C i ≤ 1) ∧
      (spanP W A * spanP W B).trace - (A ∩ B).card = ∑ i, singular C i ^ 2 := by
  refine ⟨singular_bounds _ (cross_contraction W A B ha hb), ?_⟩
  rw [← cross_trace W A B ha hb, singular_trace]

theorem cross_zero_iff :
    let C := cross W A B ha hb
    (spanP W A * spanP W B).trace = (A ∩ B).card ↔ ∀ i, singular C i = 0 := by
  dsimp only
  rw [← sub_eq_zero, (cross_excess W A B ha hb).2]
  constructor
  · intro eq i
    exact sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp
      eq i (mem_univ i))
  · intro h
    simp [h]

include ha hb in
theorem trace_pair_iff :
    (spanP W A * spanP W B).trace = (A ∩ B).card ↔
      vol W (A ∪ B) * vol W (A ∩ B) = vol W A * vol W B := by
  refine ⟨fun h => ?_, trace_pair W ha hb⟩
  have hz := (cross_zero_iff W A B ha hb).mp h
  have h1 := (cross_identity W A B ha hb).1.trans (cross_identity W A B ha hb).2
  simp only [hz, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, prod_const_one] at h1
  exact (div_eq_one_iff_eq (mul_pos (PosDef.det_pos ha) (PosDef.det_pos hb)).ne').mp h1

end Ferrers.Enumeration

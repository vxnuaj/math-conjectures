import Ferrers.Thin

/-!
# Orthonormal coordinates for the residual slice spaces

The two frames have one column per exclusive index. Orthogonal
projection off the common indexed columns can leave further common
directions, which remain in the cross matrix.
-/

open Matrix Finset
noncomputable section
namespace Ferrers.Enumeration
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

/-- Orthonormal columns with prescribed range projection. -/
structure Frame (P : Matrix X X ℝ) (Y : Type) [Fintype Y] [DecidableEq Y] where
  mat : Matrix X Y ℝ
  orth : matᴴ * mat = 1
  range_eq : mat * matᴴ = P

theorem frame_exists (P : Matrix X X ℝ) (hp : Projection P)
    (ht : P.trace = Fintype.card Y) : Nonempty (Frame P Y) := by
  classical
  let z := hp.symm.eigenvalues
  let U := hp.symm.eigenvectorUnitary
  let f := Unitary.conjStarAlgAut ℝ (Matrix X X ℝ) U
  have hd : P = f (diagonal z) := hp.symm.spectral_theorem
  have sq := hp.square
  rw [hd, ← map_mul] at sq
  have h := f.injective sq
  rw [diagonal_mul_diagonal, diagonal_eq_diagonal_iff] at h
  have zero (i : X) (ne : z i ≠ 1) : z i = 0 := by
    by_contra nz
    exact ne (mul_left_cancel₀ nz ((h i).trans (mul_one _).symm))
  let S := univ.filter fun i => z i = 1
  let V := cols U.val S
  have orth : Vᴴ * V = 1 := by
    change (U.valᴴ * U.val).submatrix (fun i : S => i.val) (fun i : S => i.val) = _
    rw [show U.valᴴ * U.val = 1 from U.property.1]
    exact submatrix_one _ Subtype.val_injective
  have ran : V * Vᴴ = P := by
    rw [hd]
    unfold f
    rw [Unitary.conjStarAlgAut_apply]
    ext i j
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [V, cols, conjTranspose_apply, submatrix_apply, id_eq, star_trivial,
      mul_diagonal, star_eq_conjTranspose]
    rw [sum_coe_sort S (fun k => U.val i k * U.val j k)]
    unfold S
    rw [sum_filter]
    refine sum_congr rfl fun k _ => ?_
    by_cases he : z k = 1
    · simp [he]
    · simp [zero k he]
  have card : Fintype.card Y = Fintype.card S := by
    rw [← ran, trace_mul_comm, orth, trace_one] at ht
    exact_mod_cast ht.symm
  let e := Fintype.equivOfCardEq card
  refine ⟨V.submatrix id e, ?_, ?_⟩
  · change (Vᴴ * V).submatrix e e = _
    rw [orth, submatrix_one _ e.injective]
  · rw [conjTranspose_submatrix, submatrix_mul_equiv, ran]
    rfl

variable (W : Matrix X X ℝ) (A B : Finset X)

def residual := spanP W A - spanP W (A ∩ B)

theorem residual_trace (ha : Free W A) :
    (residual W A B).trace = Fintype.card ↥(A \ B : Finset X) := by
  rw [residual, trace_sub, (proj_cut W ha).2,
    (proj_cut W (Free.mono W ha inter_subset_left)).2, Fintype.card_coe]
  exact sub_eq_iff_eq_add.mpr (by exact_mod_cast (card_sdiff_add_card_inter A B).symm)

def residualFrame (ha : Free W A) :
    Frame (residual W A B) ↥(A \ B : Finset X) :=
  Classical.choice (frame_exists _ (residual_proj W ha inter_subset_left)
    (residual_trace W A B ha))

/-- The cross inner products, with the first residual frame indexing columns. -/
def cross (ha : Free W A) (hb : Free W B) :=
  (residualFrame W B A hb).matᴴ * (residualFrame W A B ha).mat

theorem overlap_trace (ha : Free W A) (hb : Free W B) :
    (overlap W A B).trace =
      (spanP W A * spanP W B).trace - (A ∩ B).card := by
  rw [overlap, trace_mul_cycle, (residual_proj W ha inter_subset_left).square,
    Matrix.sub_mul, (contain W hb inter_subset_right).2,
    trace_sub, (proj_cut W (Free.mono W ha inter_subset_left)).2]

theorem overlap_residual (ha : Free W A) :
    overlap W A B = residual W A B * residual W B A * residual W A B := by
  have hi := Free.mono W ha (show A ∩ B ⊆ A from inter_subset_left)
  have z : residual W A B * spanP W (A ∩ B) = 0 := by
    rw [residual, Matrix.sub_mul, (contain W ha inter_subset_left).1,
      (proj_cut W hi).1.square, sub_self]
  rw [show residual W B A = spanP W B - spanP W (B ∩ A) from rfl, inter_comm B A, Matrix.mul_sub, z, sub_zero]
  rfl

theorem overlap_cross (ha : Free W A) (hb : Free W B) :
    let U := (residualFrame W A B ha).mat
    let C := cross W A B ha hb
    overlap W A B = U * (Cᴴ * C) * Uᴴ := by
  let E := residualFrame W A B ha
  let F := residualFrame W B A hb
  change _ = E.mat * ((F.matᴴ * E.mat)ᴴ * (F.matᴴ * E.mat)) * E.matᴴ
  conv_lhs => rw [overlap_residual W A B ha, ← E.range_eq, ← F.range_eq]
  rw [conjTranspose_mul,
    conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc]

theorem cross_trace (ha : Free W A) (hb : Free W B) :
    let C := cross W A B ha hb
    (Cᴴ * C).trace =
      (spanP W A * spanP W B).trace - (A ∩ B).card := by
  rw [← overlap_trace W A B ha hb, overlap_cross W A B ha hb]
  dsimp only
  rw [trace_mul_cycle, (residualFrame W A B ha).orth, Matrix.one_mul]

theorem cross_det (ha : Free W A) (hb : Free W B) (s : ℝ) :
    let C := cross W A B ha hb
    (1 - s • overlap W A B).det = (1 - s • (Cᴴ * C)).det := by
  rw [overlap_cross W A B ha hb]
  dsimp only
  rw [← Matrix.smul_mul, det_one_sub_mul_comm, Matrix.mul_smul, ← Matrix.mul_assoc,
    (residualFrame W A B ha).orth, Matrix.one_mul]

theorem cross_contraction (ha : Free W A) (hb : Free W B) :
    let C := cross W A B ha hb
    (1 - Cᴴ * C).PosSemidef := by
  let E := residualFrame W A B ha
  let F := residualFrame W B A hb
  have p := (residual_proj W hb (show B ∩ A ⊆ B from inter_subset_left)).compl.psd
    |>.conjTranspose_mul_mul_same E.mat
  change (E.matᴴ * (1 - residual W B A) * E.mat).PosSemidef at p
  rw [← F.range_eq, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, E.orth] at p
  change (1 - (F.matᴴ * E.mat)ᴴ * (F.matᴴ * E.mat)).PosSemidef
  rwa [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
    ← Matrix.mul_assoc F.mat, ← Matrix.mul_assoc]

end Ferrers.Enumeration

import Ferrers.Spectrum
open Matrix Finset
noncomputable section
namespace Ferrers
variable {X : Type} [Fintype X] [DecidableEq X]

theorem one_det (W : Matrix X X ℝ) {A : Finset X} (h : Free W A) (p : ℝ) :
    (1 - p • spanP W A).det = (1-p)^A.card := by
  let V := cols W A
  have hu := isUnit_iff_ne_zero.mpr (PosDef.det_pos h).ne'
  change (1 - p • (V * (Vᴴ * V)⁻¹ * Vᴴ)).det = _
  rw [← Matrix.smul_mul,det_one_sub_mul_comm,Matrix.mul_smul,← Matrix.mul_assoc,
    mul_nonsing_inv _ hu,← one_smul ℝ (1 : Matrix A A ℝ)]
  simp only [one_smul,show (1 : Matrix A A ℝ) - p • 1 = (1-p) • (1 : Matrix A A ℝ)
    by rw [sub_smul,one_smul],det_smul,det_one,mul_one,Fintype.card_coe]

theorem coupled {P Q : Matrix X X ℝ} (hp : Projection P) (hq : Projection Q)
    (p q s : ℝ) (hs : s * ((1-p)*(1-q)) = p*q) :
    1 - (p • P + q • Q) = (1 - p • P) * (1 - s • (P*Q)) * (1 - q • Q) := by
  have L : (1 - p • P) * (P*Q) = (1-p) • (P*Q) := by
    rw [Matrix.sub_mul, Matrix.one_mul,Matrix.smul_mul,← Matrix.mul_assoc,hp.square,sub_smul,one_smul]
  have R : (P*Q) * (1 - q • Q) = (1-q) • (P*Q) := by
    rw [Matrix.mul_sub, Matrix.mul_one,Matrix.mul_smul,Matrix.mul_assoc,hq.square,sub_smul,one_smul]
  rw [Matrix.mul_sub _ 1 (s • (P*Q)),Matrix.mul_one,Matrix.mul_smul,L,
    Matrix.sub_mul _ _ (1 - q • Q),Matrix.smul_mul, Matrix.smul_mul,R,smul_smul,smul_smul,mul_assoc,hs,
    Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,Matrix.smul_mul,
    Matrix.mul_smul,smul_smul]
  abel

variable (W : Matrix X X ℝ) {A B : Finset X}
def overlap (W : Matrix X X ℝ) (A B : Finset X) :=
  (spanP W A - spanP W (A ∩ B)) * spanP W B * (spanP W A - spanP W (A ∩ B))

theorem pair_det (ha : Free W A) (hb : Free W B)
    (p q s : ℝ) (hs : s * ((1-p)*(1-q)) = p*q) :
    (1 - (p • spanP W A + q • spanP W B)).det =
      (1-p)^A.card * (1-q)^B.card * (1-s)^(A ∩ B).card * (1-s • overlap W A B).det := by
  let I := A ∩ B
  let R := spanP W A - spanP W I
  have fr : Free W I := Free.mono W ha inter_subset_left
  have hr : Projection R := residual_proj W ha inter_subset_left
  have z : spanP W I * R = 0 := by
    unfold R
    rw [Matrix.mul_sub,(contain W ha (show I ⊆ A from inter_subset_left)).2,
      (proj_cut W fr).1.square,sub_self]
  have e : 1 - s • (spanP W A * spanP W B) =
      (1-s • spanP W I) * (1 - s • (R * spanP W B)) := by
    rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,
      Matrix.smul_mul,Matrix.mul_smul,← Matrix.mul_assoc,z,Matrix.zero_mul,smul_zero,
      smul_zero,sub_zero]
    unfold R
    rw [Matrix.sub_mul,(contain W hb (show I ⊆ B from inter_subset_right)).2,smul_sub]
    abel
  have f : (1 - s • overlap W A B).det = (1 - s • (R * spanP W B)).det := by
    change (1 - s • (R * spanP W B * R)).det = _
    rw [← Matrix.smul_mul,det_one_sub_mul_comm,Matrix.mul_smul,← Matrix.mul_assoc,hr.square]
  rw [coupled (proj_cut W ha).1 (proj_cut W hb).1 p q s hs,e,det_mul,det_mul,det_mul,
    one_det W ha,one_det W hb,one_det W fr,f]
  unfold I
  ring

theorem overlap_eq (ha : Free W A) (hb : Free W B) :
    vol W A * vol W B * (1 - overlap W A B).det = vol W (A ∪ B) * vol W (A ∩ B) := by
  rw [← vol_transfer W ha B,vol_proj W hb (residual_proj W ha inter_subset_left),mul_assoc]
  rfl

theorem trace_pair (ha : Free W A) (hb : Free W B)
    (he : vol W (A ∪ B) * vol W (A ∩ B) = vol W A * vol W B) :
    (spanP W A * spanP W B).trace = (↑(A ∩ B).card : ℝ) := by
  have hr := residual_proj W ha (show A ∩ B ⊆ A from inter_subset_left)
  have h := overlap_eq W ha hb
  rw [he] at h
  have pos : 0 < vol W A * vol W B := mul_pos (PosDef.det_pos ha) (PosDef.det_pos hb)
  have one := (mul_eq_left₀ pos.ne').mp h
  obtain ⟨l,r⟩ := compression hr (proj_cut W hb).1
  have z := (spectral_chord _ l r).1 one
  rw [trace_mul_cycle,hr.square,Matrix.sub_mul,(contain W hb inter_subset_right).2,
    trace_sub,(proj_cut W (Free.mono W ha inter_subset_left)).2] at z
  exact sub_eq_zero.mp z
end Ferrers

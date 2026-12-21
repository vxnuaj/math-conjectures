import Ferrers.Union
import Ferrers.Recursion
open Matrix Finset
noncomputable section
namespace Ferrers
variable {X : Type} [Fintype X] [DecidableEq X]

theorem compression {P Q : Matrix X X ℝ} (hp : Projection P) (hq : Projection Q) :
    (P * Q * P).PosSemidef ∧ (1 - P * Q * P).PosSemidef := by
  constructor
  · simpa only [hp.symm.eq] using hq.psd.mul_mul_conjTranspose_same P
  have h := (hp.compl.psd).add (hq.compl.psd.mul_mul_conjTranspose_same P)
  rwa [hp.symm.eq,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,hp.square,sub_add_sub_cancel] at h

theorem spectral_chord (L : Matrix X X ℝ) (h : L.PosSemidef) (h' : (1-L).PosSemidef) :
    ((1-L).det = 1 → L.trace = 0) ∧
    ∀ s : ℝ, 0 ≤ s → s ≤ 1 → (1 - s • L).det ≤ 1 - s * (1 - (1-L).det) := by
  let z := h.isHermitian.eigenvalues
  let U := h.isHermitian.eigenvectorUnitary
  let f := Unitary.conjStarAlgAut ℝ (Matrix X X ℝ) U
  have hd : L = f (diagonal z) := h.isHermitian.spectral_theorem
  have ek (r : ℝ) : f.symm (1-r • L) = diagonal fun i => 1-r*z i := by
    rw [map_sub,map_one,map_smul,hd,f.symm_apply_apply,← diagonal_smul,
      ← diagonal_one,diagonal_sub]
    rfl
  have ps : (f.symm (1-L)).PosSemidef := h'.conjTranspose_mul_mul_same U.val
  have e1 := ek 1
  simp only [one_smul,one_mul] at e1
  rw [e1,posSemidef_diagonal_iff] at ps
  have hz (i) : 0 ≤ z i ∧ z i ≤ 1 := ⟨h.eigenvalues_nonneg i,sub_nonneg.mp (ps i)⟩
  have ed (r : ℝ) : (1-r • L).det = ∏ i, (1-r*z i) := by
    rw [← det_diagonal,← ek]
    unfold f
    rw [Unitary.conjStarAlgAut_symm_apply,det_mul,det_mul]
    rw [mul_right_comm,← det_mul,U.property.1,det_one,one_mul]
  have ed1 := ed 1
  simp only [one_smul,one_mul] at ed1
  rw [ed1]
  constructor
  · intro e
    rw [h.isHermitian.trace_eq_sum_eigenvalues]
    apply sum_eq_zero
    intro i hi
    have b := prod_le_one (s := univ.erase i) (f := fun i => 1-z i)
      (fun j _ => ps j) (fun j _ => sub_le_self _ (hz j).1)
    rw [← prod_erase_mul _ _ hi] at e
    have le := mul_le_mul_of_nonneg_right b (ps i)
    change z i = 0
    linarith only [le,e,(hz i).1]
  · intro s hs hs'
    rw [ed]
    exact chord univ z hz hs hs'
end Ferrers

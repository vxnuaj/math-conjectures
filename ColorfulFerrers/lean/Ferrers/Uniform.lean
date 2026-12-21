import Ferrers.Deficit
import Ferrers.Glue
import Ferrers.Edit
open Finset Matrix
noncomputable section
namespace Ferrers

variable {m : ℕ}
def uniformG (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  1 - vecMulVec (fun _ => Real.sqrt (1/(m:ℝ))) (fun _ => Real.sqrt (1/(m:ℝ)))

theorem uniform_psd (m : ℕ) (hm : 0 < (m:ℝ)) : (uniformG m).PosSemidef := by
  apply rankOnePSD
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Real.sq_sqrt (by positivity)]
  exact (mul_one_div_cancel hm.ne').le

theorem uniform_det (A : Finset (Fin m)) : (cut (uniformG m) A).det = 1-A.card/(m:ℝ) := by
  let U : Matrix A Unit ℝ := Matrix.of fun _ _ => Real.sqrt (1/(m:ℝ))
  have e : cut (uniformG m) A = 1 - U * Uᴴ := by
    ext i j
    simp [cut,uniformG,U,one_apply,vecMulVec_apply,Matrix.mul_apply]
  rw [e,det_one_sub_mul_comm,det_unique]
  simp only [Matrix.sub_apply,one_apply_eq,Matrix.mul_apply,conjTranspose_apply,U,of_apply,
    star_trivial,Real.mul_self_sqrt (show 0 ≤ 1/(m:ℝ) by positivity),sum_const,nsmul_eq_mul,
    card_univ,Fintype.card_coe,mul_one_div]

theorem uniform_overlap (W : Matrix (Fin m) (Fin m) ℝ) (hw : Wᴴ * W = uniformG m)
    (hm : 0 < (m:ℝ)) {A B : Finset (Fin m)} (ha : Free W A) (hb : Free W B) :
    (↑(A ∩ B).card : ℝ) + ((A \ B).card : ℝ) * (B \ A).card / (m:ℝ)^2 ≤
    (spanP W A * spanP W B).trace := by
  let L := overlap W A B
  have hr := residual_proj W ha (show A ∩ B ⊆ A from inter_subset_left)
  obtain ⟨l,r⟩ := compression hr (proj_cut W hb).1
  have tl := trace_lower _ l r
  conv_rhs at tl => rw [trace_mul_cycle,hr.square,Matrix.sub_mul,(contain W hb inter_subset_right).2,
    trace_sub,(proj_cut W (Free.mono W ha inter_subset_left)).2]
  change 1-(1-L).det ≤ _ at tl
  have eq := overlap_eq W ha hb
  have hv (S) : vol W S = 1-S.card/(m:ℝ) := by rw [vol,hw,uniform_det]
  have pos : 0 < vol W A * vol W B := mul_pos (PosDef.det_pos ha) (PosDef.det_pos hb)
  have le (S : Finset (Fin m)) : vol W S ≤ 1 := by rw [hv];exact sub_le_self _ (by positivity)
  have up := mul_le_one₀ (le A) (show 0 ≤ vol W B from (PosDef.det_pos hb).le) (le B)
  have e : vol W A * vol W B * (1-(1-L).det) =
      ((A \ B).card : ℝ) * (B \ A).card / (m:ℝ)^2 := by
    rw [mul_sub,mul_one,show vol W A * vol W B * (1-L).det = _ from eq]
    simp only [hv]
    have ea : ((A \ B).card : ℝ) + (A ∩ B).card = A.card := by
      exact_mod_cast card_sdiff_add_card_inter A B
    have eb : ((B \ A).card : ℝ) + (A ∩ B).card = B.card := by
      rw [inter_comm];exact_mod_cast card_sdiff_add_card_inter B A
    have eu : ((A ∪ B).card : ℝ) + (A ∩ B).card = (A.card:ℝ) + B.card := by
      exact_mod_cast card_union_add_card_inter A B
    rw [show ((A ∪ B).card : ℝ) = A.card + (B.card:ℝ) - (A ∩ B).card by linarith,
      ← ea,← eb]
    field_simp
    ring
  have nn : 0 ≤ 1-(1-L).det := nonneg_of_mul_nonneg_right
    (le_trans (by positivity) e.ge) pos
  rw [add_comm,← le_sub_iff_add_le,← e]
  exact (mul_le_of_le_one_left nn up).trans tl
end Ferrers

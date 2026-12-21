import Ferrers.Reverse
import Ferrers.Stability
open Finset Matrix
noncomputable section
namespace Ferrers
variable {m : ℕ} {J : Type} [Fintype J]
theorem uniform_upper (W : Matrix (Fin m) (Fin m) ℝ) (hw : Wᴴ * W = uniformG m)
    (hm : 0 < (m:ℝ)) {A B : Finset (Fin m)} (ha : Free W A) (hb : Free W B)
    (small : 2 * (A ∪ B).card ≤ m) :
    (spanP W A * spanP W B).trace ≤ (↑(A ∩ B).card : ℝ) + 4 * (((A \ B).card : ℝ) * (B \ A).card / (m:ℝ)^2) := by
  let L := overlap W A B
  have hr := residual_proj W ha (show A ∩ B ⊆ A from inter_subset_left)
  obtain ⟨l,r⟩ := compression hr (proj_cut W hb).1
  have tl : (1-L).det * (1+L.trace) ≤ 1 := trace_upper _ l r
  have et : L.trace = (spanP W A * spanP W B).trace - (↑(A ∩ B).card : ℝ) := by
    unfold L overlap
    rw [trace_mul_cycle,hr.square,Matrix.sub_mul,(contain W hb inter_subset_right).2,
      trace_sub,(proj_cut W (Free.mono W ha inter_subset_left)).2]
  have eq := overlap_eq W ha hb
  have hv (S) : vol W S = 1-S.card/(m:ℝ) := by rw [vol,hw,uniform_det]
  have pos : 0 < vol W A * vol W B := mul_pos (PosDef.det_pos ha) (PosDef.det_pos hb)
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
  have bound (S : Finset (Fin m)) (hs : S ⊆ A ∪ B) : 1/2 ≤ vol W S := by
    rw [hv,le_sub_comm,div_le_iff₀ hm]
    have l : (2:ℝ) * (S.card:ℝ) ≤ m := by exact_mod_cast (Nat.mul_le_mul_left 2 (card_le_card hs)).trans small
    linarith
  have hmin := mul_le_mul (bound _ (Subset.rfl)) (bound (A ∩ B)
    (inter_subset_left.trans subset_union_left)) (by norm_num) (by linarith [bound _ (Subset.rfl)])
  change vol W A * vol W B * (1-L).det = _ at eq
  rw [← eq] at hmin
  have tn : 0 ≤ L.trace := l.trace_nonneg
  rw [add_comm,← sub_le_iff_le_add,← et,← e]
  linarith only [mul_le_mul_of_nonneg_left tl pos.le,mul_le_mul_of_nonneg_right hmin tn]

variable (C : J → Finset (Fin m))
theorem excess_upper (W : Matrix (Fin m) (Fin m) ℝ) (hw : Wᴴ * W = uniformG m)
    (hm : 0 < (m:ℝ)) (h : ∀ a, Free W (C a)) (r : ℝ) (hr : 0 ≤ r) :
    ∀ (_ : ∀ a b, 2 * (C a ∪ C b).card ≤ m),
    let M := mix (fun a => spanP W (C a)) (fun _ => r)
    (M*M).trace - ∑ i, load C (fun _ => r) i ^ 2 ≤
      r * (r * (4 * (2 * crossings C / (m:ℝ)^2))) := by
  intro small
  rw [← crossing_flip,load_square]
  simp only [mix,sum_mul_sum,Matrix.smul_mul,Matrix.mul_smul,trace_sum,trace_smul,
    smul_eq_mul,← sum_sub_distrib]
  simp only [sum_div,mul_sum]
  refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
  rw [sub_le_iff_le_add,← mul_add,← mul_add,add_comm _ (↑(C a ∩ C b).card : ℝ)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (uniform_upper W hw hm
    (h a) (h b) (small a b)) hr) hr
end Ferrers

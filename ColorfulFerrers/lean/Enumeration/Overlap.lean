import Enumeration.Singular
import Ferrers.Stability

/-!
# Exact graph overlap

With a one-color Gram matrix the overlap has rank at most one.
Factoring it through a single column avoids choosing coordinates in an
empty residual space. The trace formula applies to arbitrary row weights.
-/

open Finset Matrix
noncomputable section
namespace Ferrers.Enumeration
variable {X : Type} [Fintype X] [DecidableEq X]

def rowGram (p : X → ℝ) :=
  1 - vecMulVec (fun i => Real.sqrt (p i)) (fun i => Real.sqrt (p i))

omit [Fintype X] in
theorem row_det (p : X → ℝ) (hp : ∀ i, 0 ≤ p i) (A : Finset X) :
    (cut (rowGram p) A).det = 1 - ∑ i ∈ A, p i := by
  let U : Matrix A Unit ℝ := Matrix.of fun i _ => Real.sqrt (p i.val)
  have e : cut (rowGram p) A = 1 - U * Uᴴ := by
    ext i j
    simp [cut, rowGram, U, one_apply, vecMulVec_apply, Matrix.mul_apply]
  rw [e, det_one_sub_mul_comm, det_unique, Matrix.sub_apply, one_apply_eq]
  simp only [Matrix.mul_apply, U, of_apply, conjTranspose_apply,
    star_trivial, Real.mul_self_sqrt (hp _), sum_coe_sort]

variable (p : X → ℝ) (W : Matrix X X ℝ) (hw : Wᴴ * W = rowGram p)
  (A B : Finset X) (ha : Free W A)

def rowDirection (S : Finset X) : Matrix X Unit ℝ :=
  cols W S * ((cols W S)ᴴ * cols W S)⁻¹ *
    Matrix.of (fun i _ => Real.sqrt (p i.val))

include hw in
theorem outside_projection (S : Finset X) (b : B) (hb : b.val ∉ S) (i : X) :
    (spanP W S * cols W B) i b =
      rowDirection p W S i () * (-Real.sqrt (p b.val)) := by
  have pair (a : S) : ((cols W S)ᴴ * cols W B) a b =
      Real.sqrt (p a.val) * (-Real.sqrt (p b.val)) := by
    change (Wᴴ * W) a.val b.val = _
    have ne : a.val ≠ b.val := fun h => hb (h ▸ a.property)
    rw [hw, rowGram, Matrix.sub_apply, one_apply_ne ne, zero_sub, vecMulVec_apply, mul_neg]
  rw [spanP, proj, Matrix.mul_assoc _ (cols W S)ᴴ, Matrix.mul_apply, rowDirection]
  conv_rhs => rw [Matrix.mul_apply, sum_mul]
  exact sum_congr rfl fun a _ => by rw [pair, of_apply, mul_assoc]

include hw ha in
theorem residual_rank_one :
    ∃ (C : Matrix X Unit ℝ) (D : Matrix Unit B ℝ),
      residual W A B * cols W B = C * D := by
  let D : Matrix Unit B ℝ := Matrix.of fun _ b =>
    if b.val ∈ A then 0 else -Real.sqrt (p b.val)
  refine ⟨rowDirection p W A - rowDirection p W (A ∩ B), D, ?_⟩
  ext i b
  rw [residual, Matrix.sub_mul, Matrix.sub_apply]
  conv_rhs => rw [Matrix.mul_apply, Fintype.sum_unique, Matrix.sub_apply]
  by_cases h : b.val ∈ A
  · have hi : b.val ∈ A ∩ B := mem_inter.mpr ⟨h,b.property⟩
    have fixed (S : Finset X) (free : Free W S) (hs : b.val ∈ S) :
        (spanP W S * cols W B) i b = W i b.val :=
      congrArg (fun M : Matrix X S ℝ => M i ⟨b.val,hs⟩) (proj_maps (cols W S) free)
    rw [fixed A ha h, fixed _ (Free.mono W ha inter_subset_left) hi, sub_self]
    simp [D,h]
  · have ni : b.val ∉ A ∩ B := fun hm => h (mem_inter.mp hm).1
    rw [outside_projection p W hw B A b h, outside_projection p W hw B _ b ni]
    simp only [D, of_apply, if_neg h, sub_mul]

include hw ha in
theorem overlap_rank_one :
    ∃ (C : Matrix X Unit ℝ) (D : Matrix Unit X ℝ), overlap W A B = C * D := by
  obtain ⟨C,D,e⟩ := residual_rank_one p W hw A B ha
  let V := cols W B
  refine ⟨C, D * (Vᴴ * V)⁻¹ * Vᴴ * residual W A B, ?_⟩
  change residual W A B * (V * (Vᴴ * V)⁻¹ * Vᴴ) * residual W A B = _
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, show residual W A B * V = _ from e]
  simp only [Matrix.mul_assoc]

include hw ha in
theorem overlap_det_trace :
    (1 - overlap W A B).det = 1 - (overlap W A B).trace := by
  obtain ⟨C,D,e⟩ := overlap_rank_one p W hw A B ha
  rw [e, det_one_sub_mul_comm, trace_mul_comm C D, det_unique, Matrix.sub_apply,
    one_apply_eq, Matrix.trace, Fintype.sum_unique]
  rfl

include hw ha in
theorem weighted_overlap (hb : Free W B) (hp : ∀ i, 0 ≤ p i) :
    (spanP W A * spanP W B).trace - (A ∩ B).card =
      (∑ i ∈ A \ B, p i) * (∑ i ∈ B \ A, p i) /
      ((1 - ∑ i ∈ A, p i) * (1 - ∑ i ∈ B, p i)) := by
  have v (S) : vol W S = 1 - ∑ i ∈ S, p i := by rw [vol, hw, row_det p hp]
  have pos : 0 < vol W A * vol W B := mul_pos (PosDef.det_pos ha) (PosDef.det_pos hb)
  have e := overlap_eq W ha hb
  rw [overlap_det_trace p W hw A B ha, overlap_trace W A B ha hb] at e
  rw [← v, ← v, eq_div_iff pos.ne', mul_comm]
  rw [mul_sub, mul_one] at e
  rw [show vol W A * vol W B * ((spanP W A * spanP W B).trace - (A ∩ B).card) =
      vol W A * vol W B - vol W (A ∪ B) * vol W (A ∩ B) by linarith only [e]]
  simp only [v]
  have eu := sum_union_inter (s₁ := A) (s₂ := B) (f := p)
  rw [← sdiff_inter_self_left A B, ← sdiff_inter_self_right B A,
    sum_sdiff_eq_sub inter_subset_left, sum_sdiff_eq_sub inter_subset_right,
    eq_sub_of_add_eq eu]
  ring

theorem uniform_overlap_exact {m : ℕ} (W : Matrix (Fin m) (Fin m) ℝ)
    (hw : Wᴴ * W = uniformG m) (hm : 0 < (m : ℝ))
    (A B : Finset (Fin m)) (ha : Free W A) (hb : Free W B) :
    (spanP W A * spanP W B).trace - (A ∩ B).card =
      ((A \ B).card : ℝ) * (B \ A).card / (((m:ℝ) - A.card) * ((m:ℝ) - B.card)) := by
  rw [weighted_overlap (fun _ => 1/(m:ℝ)) W hw A B ha hb (fun _ => by positivity)]
  simp only [sum_const, nsmul_eq_mul, mul_one_div]
  have sub (c : ℝ) : 1 - c / m = (m - c) / m := by rw [sub_div, div_self hm.ne']
  rw [sub, sub, div_mul_div_comm, div_mul_div_comm]
  exact div_div_div_cancel_right₀ (mul_ne_zero hm.ne' hm.ne') _ _

end Ferrers.Enumeration

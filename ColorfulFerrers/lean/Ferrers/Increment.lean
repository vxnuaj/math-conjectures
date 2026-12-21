import Ferrers.Stack
open Matrix Finset
noncomputable section
namespace Ferrers

variable {X : Type} [Fintype X] [DecidableEq X]
theorem update_det (B Q : Matrix X X ℝ) (hb : B.PosDef) (hq : Projection Q)
    (p : ℝ) (hp : 0 ≤ p) (hf : (B - p • Q).PosSemidef) :
    (1 - p • (Q * B⁻¹ * Q)).PosSemidef ∧
    (B - p • Q).det = B.det * (1 - p • (Q * B⁻¹ * Q)).det := by
  letI : Invertible (1 : Matrix X X ℝ) := invertibleOne
  letI := hb.isUnit.invertible
  let C := Real.sqrt p • Q
  have he : C * Cᴴ = p • Q := by
    unfold C
    rw [conjTranspose_smul,star_trivial,hq.symm.eq,Matrix.smul_mul,
      Matrix.mul_smul,smul_smul,← sq (Real.sqrt p),Real.sq_sqrt hp,hq.square]
  have hx : Cᴴ * B⁻¹ * C = p • (Q * B⁻¹ * Q) := by
    simp only [C,conjTranspose_smul,star_trivial,hq.symm.eq,Matrix.smul_mul,
      Matrix.mul_smul,smul_smul,← sq,Real.sq_sqrt hp]
  rw [← hx,← he]
  constructor
  · apply (PosDef.fromBlocks₁₁ C 1 hb).mp
    apply (PosDef.fromBlocks₂₂ B C PosDef.one).mpr
    simpa only [show (1 : Matrix X X ℝ)⁻¹ = 1 by simp,Matrix.mul_one,he] using hf
  · have eq := det_fromBlocks₁₁ B C Cᴴ (1 : Matrix X X ℝ)
    rw [det_fromBlocks₂₂,invOf_one,invOf_eq_nonsing_inv,det_one,one_mul,Matrix.mul_one] at eq
    exact eq

def diagOn (T : Finset X) : Matrix X X ℝ :=
  diagonal fun i => if i ∈ T then 1 else 0

theorem diag_projection (T : Finset X) : Projection (diagOn T) := by
  constructor
  · ext i j
    by_cases ne : i = j
    · subst j; simp [diagOn]
    · simp [diagOn,ne,Ne.symm ne]
  · rw [diagOn,diagonal_mul_diagonal]
    congr 1
    funext x
    split <;> simp

theorem proj_on (T : Finset X) (W : Matrix X T ℝ) (hw : (Wᴴ * W).PosDef)
    (hs : ∀ i ∉ T, ∀ j, W i j = 0) : proj W = diagOn T := by
  have hp := proj_spec W hw
  have ht := diag_projection T
  have eq : diagOn T * W = W := by
    ext i j
    rw [diagOn,diagonal_mul]
    split
    · exact one_mul _
    · rename_i h; rw [hs i h j,mul_zero]
  have l : diagOn T * proj W = proj W := by
    unfold proj
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,eq]
  have r := congrArg Matrix.conjTranspose l
  rw [conjTranspose_mul,hp.1.symm.eq,ht.symm.eq] at r
  have diff : Projection (diagOn T - proj W) := by
    refine ⟨ht.symm.sub hp.1.symm, ?_⟩
    rw [Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,ht.square,hp.1.square,l,r,sub_self,sub_zero]
  apply Eq.symm
  apply sub_eq_zero.mp
  rw [← diff.psd.trace_eq_zero_iff,trace_sub,hp.2,Fintype.card_coe,diagOn,trace_diagonal,
      ← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_one,sub_self]

variable {n : ℕ}
def Initial (T : Finset (Fin n)) := ∀ i ∈ T, ∀ j, j ≤ i → j ∈ T

theorem step_comparison (M : Matrix (Fin n) (Fin n) ℝ) (T : Finset (Fin n)) (ht : Initial T)
    (b : Fin n → ℝ) (p : ℝ) (hp : 0 < p)
    (ord : ∀ i ∈ T, ∀ j ∈ T, i ≤ j → b j ≤ b i)
    (hb : ∀ i ∈ T, p < 1-b i)
    (dom : Dominates (fun i => M i i) b)
    (hold : (1-M).PosDef) (hf : (1 - M - p • diagOn T).PosSemidef) :
    (1 - M - p • diagOn T).det ≤ (1-M).det * ∏ i ∈ T, (1-p/(1-b i)) := by
  obtain ⟨ps,eq⟩ := update_det _ _ hold (diag_projection T) p hp.le hf
  rw [eq]
  apply mul_le_mul_of_nonneg_left _ hold.det_pos.le
  let a := fun i => if i ∈ T then 1-p/(1-b i) else 1
  let c := fun i => if i ∈ T then p/((1-b i)*(1-b i-p)) else 0
  have t (i) (h : i ∈ T) := hp.trans (hb i h)
  have u (i) (h : i ∈ T) := sub_pos.mpr (hb i h)
  have v (i) (h : i ∈ T) : 0 < 1-p/(1-b i) :=
    sub_pos.mpr ((div_lt_one (t i h)).mpr (hb i h))
  have w (i) (h : i ∈ T) := mul_pos (t i h) (u i h)
  have hc (i) : 0 ≤ c i := by
    unfold c
    split
    · exact (div_pos hp (w _ (by assumption))).le
    · exact le_rfl
  have ha (i) : 0 < a i := by
    unfold a
    split
    · exact v _ (by assumption)
    · exact one_pos
  have hh := dom c (by
    intro i j hij
    by_cases hj : j ∈ T
    · have hi := ht j hj i hij
      simp only [c,if_pos hi,if_pos hj]
      apply div_le_div_of_nonneg_left hp.le (w i hi)
      apply mul_le_mul _ _ (u i hi).le (t j hj).le <;> linarith only [ord i hi j hj hij]
    · simpa only [c,if_neg hj] using hc i) hc
  have he : (∏ i, a i) = ∏ i ∈ T, (1-p/(1-b i)) := by
    unfold a
    rw [← prod_filter,filter_mem_eq_inter,univ_inter]
  rw [← he]
  apply tangent _ ps a ha
  apply le_trans _ (neg_nonpos.mpr hh)
  rw [← sum_neg_distrib]
  refine sum_le_sum fun i _ => ?_
  simp only [diagOn,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,one_apply_eq,
      mul_diagonal,diagonal_mul]
  by_cases hi : i ∈ T
  · simp only [a,c,if_pos hi,one_mul,mul_one]
    have it := inverse_tangent _ hold i (1-b i)⁻¹
    rw [Matrix.sub_apply,one_apply_eq] at it
    have ht' := t i hi
    have hu := u i hi
    rw [sub_le_iff_le_add,div_le_iff₀ (v i hi)]
    apply le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_left it hp.le) 1)
    exact le_of_eq (by field_simp; ring)
  · simp [a,c,hi]
end Ferrers

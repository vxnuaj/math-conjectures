import Ferrers.Kernel

open Matrix Finset
noncomputable section
namespace Ferrers
variable {n : ℕ}

theorem hadamard (M : Matrix (Fin n) (Fin n) ℝ) (hm : M.PosSemidef) :
    M.det ≤ ∏ i, M i i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_succ]
    exact (peel _ hm).trans (mul_le_mul_of_nonneg_left
      (ih _ (hm.submatrix Fin.succ)) hm.diag_nonneg)

/-- A diagonal supporting plane for the determinant, in multiplicative form. -/
theorem tangent (M : Matrix (Fin n) (Fin n) ℝ) (hm : M.PosSemidef)
    (a : Fin n → ℝ) (ha : ∀ i, 0 < a i)
    (h : ∑ i, (M i i / a i - 1) ≤ 0) : M.det ≤ ∏ i, a i := by
  have hp := prod_pos (s := univ) fun i _ => ha i
  by_cases z : M.det = 0
  · exact z.le.trans hp.le
  have pos (i : Fin n) : 0 < M i i / a i :=
    div_pos (hm.posDef_iff_det_ne_zero.mpr z).diag_pos (ha i)
  apply (hadamard M hm).trans
  rw [← div_le_one hp, ← prod_div_distrib]
  rw [← Real.log_nonpos_iff (prod_pos (fun i _ => pos i)).le,
    Real.log_prod (fun i _ => (pos i).ne')]
  exact le_trans (sum_le_sum fun i _ => Real.log_le_sub_one_of_pos (pos i)) h

/-- Weighted form of prefix dominance, with the coordinates in decreasing order. -/
def Dominates (d b : Fin n → ℝ) :=
  ∀ c : Fin n → ℝ, Antitone c → (∀ i, 0 ≤ c i) → 0 ≤ ∑ i, c i * (d i - b i)

theorem flag_bound (M : Matrix (Fin n) (Fin n) ℝ) (h : (1 - M).PosSemidef)
    (b : Fin n → ℝ) (ord : Antitone b) (hb : ∀ i, b i < 1)
    (dom : Dominates (fun i => M i i) b) :
    (1 - M).det ≤ ∏ i, (1 - b i) := by
  have ht (i) := sub_pos.mpr (hb i)
  apply tangent _ h _ ht
  have e := dom (fun i => (1-b i)⁻¹)
    (fun i j hij => one_div_le_one_div_of_le (ht i) (sub_le_sub_left (ord hij) 1) |>
      (by simpa using ·)) (fun i => (inv_pos.mpr (ht i)).le)
  apply le_trans _ (neg_nonpos.mpr e)
  rw [← sum_neg_distrib]
  refine sum_le_sum fun i _ => le_of_eq ?_
  simp only [Matrix.sub_apply, one_apply_eq]
  have ht0 := ht i
  field_simp
  ring

/-- Matrix tangent to the inverse at a positive scalar multiple of the identity. -/
theorem inverse_tangent {J : Type} [Fintype J] [DecidableEq J] (A : Matrix J J ℝ)
    (hA : A.PosDef) (i : J) (u : ℝ) :
    2*u - u^2 * A i i ≤ A⁻¹ i i := by
  have h := hA.inv.posSemidef.mul_mul_conjTranspose_same (1 - u • A)
  rw [conjTranspose_sub, conjTranspose_one, conjTranspose_smul, hA.isHermitian.eq,
    star_trivial, sub_mul, one_mul, smul_mul_assoc, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA.det_pos.ne'),
    Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, sub_mul, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hA.det_pos.ne'),
    smul_mul_assoc, one_mul] at h
  have e := h.diag_nonneg (i := i)
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, one_apply_eq] at e
  linarith

/-- Compression to a coordinate subspace. A change of orthonormal basis allows
any specified subspace and any flag in it. -/
theorem increment {J : Type} [Fintype J] [DecidableEq J] (A : Matrix J J ℝ)
    (hA : A.PosDef) (f : Fin n → J) (p : ℝ) (hp : 0 < p)
    (h : (1 - p • (A⁻¹.submatrix f f)).PosSemidef)
    (b : Fin n → ℝ) (ord : Antitone b) (hb : ∀ i, p < 1-b i)
    (dom : Dominates (fun i => 1 - A (f i) (f i)) b) :
    (1 - p • (A⁻¹.submatrix f f)).det ≤ ∏ i, (1 - p / (1-b i)) := by
  have ht (i) := hp.trans (hb i)
  have hn (i) := sub_pos.mpr (hb i)
  apply tangent _ h _ (fun i => sub_pos.mpr ((div_lt_one (ht i)).mpr (hb i)))
  have hc (i) := mul_pos (ht i) (hn i)
  have e := dom (fun i => p / ((1-b i)*(1-b i-p)))
    (fun i j hij => div_le_div_of_nonneg_left hp.le (hc i)
      (mul_le_mul (sub_le_sub_left (ord hij) _) (by linarith only [ord hij])
        (hn i).le (ht j).le)) (fun i => (div_pos hp (hc i)).le)
  apply le_trans _ (neg_nonpos.mpr e)
  rw [← sum_neg_distrib]
  refine sum_le_sum fun i _ => ?_
  simp only [Matrix.sub_apply, Matrix.smul_apply, one_apply_eq, submatrix_apply, smul_eq_mul]
  have it := inverse_tangent A hA (f i) (1-b i)⁻¹
  have t := ht i
  have u := hn i
  have v : 0 < 1-p/(1-b i) := sub_pos.mpr ((div_lt_one t).mpr (hb i))
  rw [sub_le_iff_le_add, div_le_iff₀ v]
  apply le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_left it hp.le) 1)
  exact le_of_eq (by field_simp; ring)

end Ferrers

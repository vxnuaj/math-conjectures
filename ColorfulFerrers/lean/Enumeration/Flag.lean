import Ferrers.Glue

/-!
# Rigidity for the diagonal tangent and flag bounds
-/

open Matrix Finset
noncomputable section
namespace Ferrers.Enumeration

variable {X : Type} [Fintype X] [DecidableEq X]

/-- The equality case of the determinant bound at trace equal to the order. -/
theorem trace_rigidity (M : Matrix X X ℝ) (hm : M.PosSemidef)
    (ht : M.trace ≤ Fintype.card X) (hd : M.det = 1) : M = 1 := by
  let z := hm.isHermitian.eigenvalues
  have p := hm.posDef_iff_det_ne_zero.mpr (hd.trans_ne one_ne_zero)
  have pos (i) : 0 < z i := p.eigenvalues_pos i
  rw [hm.isHermitian.det_eq_prod_eigenvalues] at hd
  rw [hm.isHermitian.trace_eq_sum_eigenvalues] at ht
  change ∏ i, z i = 1 at hd
  change ∑ i, z i ≤ Fintype.card X at ht
  have eq : ∑ i, Real.log (z i) = ∑ i, (z i - 1) := by
    refine le_antisymm (sum_le_sum fun i _ => Real.log_le_sub_one_of_pos (pos i)) ?_
    rw [← Real.log_prod (fun i _ => (pos i).ne'), hd, Real.log_one, sum_sub_distrib]
    simpa using sub_nonpos.mpr ht
  have ze : z = fun _ => 1 := by
    funext i
    by_contra ne
    exact (Real.log_lt_sub_one_of_pos (pos i) ne).ne
      ((sum_eq_sum_iff_of_le (fun j _ => Real.log_le_sub_one_of_pos (pos j))).mp eq i (mem_univ i))
  have e : M = Unitary.conjStarAlgAut ℝ _ hm.isHermitian.eigenvectorUnitary (diagonal z) :=
    hm.isHermitian.spectral_theorem
  rwa [ze, diagonal_one, map_one] at e

/-- Equality in the supporting-plane bound forces all prescribed
diagonal entries and zero off-diagonal entries. -/
theorem tangent_eq_iff (M : Matrix X X ℝ) (hm : M.PosSemidef)
    (a : X → ℝ) (ha : ∀ i, 0 < a i)
    (h : ∑ i, (M i i / a i - 1) ≤ 0) :
    M.det = ∏ i, a i ↔ M = diagonal a := by
  refine ⟨fun eq => ?_, fun he => he.symm ▸ det_diagonal⟩
  let d := fun i => (Real.sqrt (a i))⁻¹
  have dp (i) : 0 < d i := inv_pos.mpr (Real.sqrt_pos.mpr (ha i))
  have ds (i) : d i ^ 2 = (a i)⁻¹ := by
    unfold d
    rw [inv_pow, Real.sq_sqrt (ha i).le]
  let D := diagonal d
  have hd : Dᴴ = D := by simp [D]
  have ps := hm.mul_mul_conjTranspose_same D
  rw [hd] at ps
  have ht : (D * M * D).trace ≤ Fintype.card X := by
    have he (i) : (D * M * D) i i = M i i / a i := by
      unfold D
      rw [mul_diagonal, diagonal_mul,
        mul_comm (d i), mul_assoc, ← sq, ds, div_eq_mul_inv]
    simp only [Matrix.trace, diag_apply, he]
    simpa [sum_sub_distrib, sub_nonpos] using h
  have he : (D * M * D).det = 1 := by
    rw [det_mul, det_mul, mul_right_comm, ← sq, eq, show D = diagonal d from rfl,
      det_diagonal, ← prod_pow, ← prod_mul_distrib]
    exact prod_eq_one fun i _ => by rw [ds, inv_mul_cancel₀ (ha i).ne']
  have e := trace_rigidity _ ps ht he
  ext i j
  have hij := congrArg (fun B : Matrix X X ℝ => B i j) e
  simp only [D, mul_diagonal, diagonal_mul, one_apply] at hij
  apply mul_left_cancel₀ (dp i).ne'
  apply mul_right_cancel₀ (dp j).ne'
  rw [hij]
  by_cases ij : i = j
  · subst j
    rw [if_pos rfl, diagonal_apply_eq, mul_comm (d i), mul_assoc, ← sq, ds, mul_inv_cancel₀ (ha i).ne']
  · rw [if_neg ij, diagonal_apply_ne _ ij, mul_zero, zero_mul]

variable {n : ℕ}

theorem tangent_sharp (M : Matrix (Fin n) (Fin n) ℝ) (hm : M.PosSemidef)
    (a : Fin n → ℝ) (ha : ∀ i, 0 < a i)
    (h : ∑ i, (M i i / a i - 1) ≤ 0) :
    M.det ≤ ∏ i, a i ∧ (M.det = ∏ i, a i ↔ M = diagonal a) :=
  ⟨tangent M hm a ha h, tangent_eq_iff M hm a ha h⟩

theorem flag_eq_diagonal (M : Matrix (Fin n) (Fin n) ℝ) (h : (1 - M).PosSemidef)
    (b : Fin n → ℝ) (ord : Antitone b) (hb : ∀ i, b i < 1)
    (dom : Dominates (fun i => M i i) b) :
    (1 - M).det = ∏ i, (1 - b i) ↔ M = diagonal b := by
  have ht (i) := sub_pos.mpr (hb i)
  have e := dom (fun i => (1-b i)⁻¹)
    (fun i j hij => by simpa using one_div_le_one_div_of_le (ht i) (sub_le_sub_left (ord hij) 1))
    (fun i => (inv_pos.mpr (ht i)).le)
  have le : ∑ i, ((1-M) i i / (1-b i) - 1) ≤ 0 := by
    apply le_trans _ (neg_nonpos.mpr e)
    rw [← sum_neg_distrib]
    refine sum_le_sum fun i _ => le_of_eq ?_
    simp only [Matrix.sub_apply, one_apply_eq]
    have := ht i
    field_simp
    ring
  rw [tangent_eq_iff _ h _ ht le, ← diagonal_sub, diagonal_one, sub_right_inj]

omit [DecidableEq X] in
theorem trace_symm_square (M : Matrix X X ℝ) (hm : M.IsHermitian) :
    (M * M).trace = ∑ i, ∑ j, M i j ^ 2 := by
  have h (i j) : M j i = M i j := by simpa using hm.apply i j
  simp only [trace, diag_apply, Matrix.mul_apply]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [h i j, sq]

theorem flag_sharp (M : Matrix (Fin n) (Fin n) ℝ) (h : (1 - M).PosSemidef)
    (b : Fin n → ℝ) (ord : Antitone b) (hb : ∀ i, 0 ≤ b i ∧ b i < 1)
    (dom : Dominates (fun i => M i i) b) :
    (1 - M).det ≤ ∏ i, (1 - b i) ∧
      ((1 - M).det = ∏ i, (1 - b i) ↔ (M * M).trace = ∑ i, b i ^ 2) := by
  have hl := fun i => (hb i).2
  refine ⟨flag_bound M h b ord hl dom, ?_⟩
  rw [flag_eq_diagonal M h b ord hl dom]
  constructor
  · intro e
    rw [e, diagonal_mul_diagonal, trace_diagonal]
    simp only [sq]
  · intro e
    have hm : M.IsHermitian := by
      simpa using (PosSemidef.one.isHermitian.sub h.isHermitian)
    rw [trace_symm_square M hm] at e
    exact square_rigidity M b ord (fun i => (hb i).1) dom e

end Ferrers.Enumeration

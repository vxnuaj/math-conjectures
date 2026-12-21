import Ferrers.Split
open Matrix Finset
namespace Ferrers
variable {n : ℕ}

theorem pivot (M : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (h : M.PosSemidef) :
    ∃ u : Fin (n+1) → ℝ, (∀ j, u 0 * u j = M 0 j) ∧ (M - vecMulVec u u).PosSemidef := by
  have symm (j) : M j 0 = M 0 j := by simpa using h.isHermitian.apply 0 j
  by_cases z : M 0 0 = 0
  · have he := (h.dotProduct_mulVec_zero_iff (Pi.single 0 1)).mp (by
      rw [star_trivial, mulVec_single_one, single_dotProduct]; simp [z])
    rw [mulVec_single_one] at he
    refine ⟨0, fun j => ?_, ?_⟩
    · rw [← symm]; exact (zero_mul _).trans (congrFun he j).symm
    · simpa using h
  let t := Real.sqrt (M 0 0)
  have ht : t ^ 2 = M 0 0 := Real.sq_sqrt h.diag_nonneg
  have nt : t ≠ 0 := fun e => z (by rw [← ht,e]; norm_num)
  let u := fun j => M 0 j / t
  refine ⟨u, fun j => ?_, ?_⟩
  · change M 0 0 / t * (M 0 j / t) = M 0 j
    field_simp
    rw [ht]
  let D := Matrix.of fun (i : Fin (n+1)) j => if i = 0 then M 0 j / M 0 0 else 0
  have he : (1 - D)ᴴ * M * (1 - D) = M - vecMulVec u u := by
    rw [conjTranspose_sub, conjTranspose_one, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub,
        Matrix.mul_one, Matrix.sub_mul]
    ext i j
    simp [Matrix.mul_apply, D, vecMulVec_apply, u, ite_mul, mul_ite, symm, div_mul_eq_mul_div]
    field_simp
    ring_nf
    simp [ht]
    ring
  rw [← he]
  exact h.conjTranspose_mul_mul_same _

theorem triangular (M : Matrix (Fin n) (Fin n) ℝ) (h : M.PosSemidef) :
    ∃ W : Matrix (Fin n) (Fin n) ℝ, Wᴴ * W = M ∧ ∀ i j, j < i → W i j = 0 := by
  induction n with
  | zero =>
    refine ⟨0, ?_, fun i => Fin.elim0 i⟩
    ext i; exact Fin.elim0 i
  | succ n ih =>
    obtain ⟨u,hu,hr⟩ := pivot M h
    obtain ⟨R,eq,tri⟩ := ih _ (hr.submatrix Fin.succ)
    let W : Matrix (Fin (n+1)) (Fin (n+1)) ℝ :=
      Matrix.of (Fin.cases u (fun i => Fin.cases 0 (R i)))
    have w0 (j) : W 0 j = u j := rfl
    have ws (i : Fin n) : W i.succ 0 = 0 := rfl
    have wt (i j : Fin n) : W i.succ j.succ = R i j := rfl
    refine ⟨W,?_,?_⟩
    · ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_succ]
      simp only [conjTranspose_apply, star_trivial, w0]
      cases i using Fin.cases
      · simp [ws,hu]
      case succ i =>
        cases j using Fin.cases
        · simp [ws,mul_comm _ (u 0),hu,show M i.succ 0 = M 0 i.succ by
            simpa using h.isHermitian.apply 0 i.succ]
        case succ j =>
          have h' := congrArg (fun A => A i j) eq
          simp only [Matrix.mul_apply, conjTranspose_apply, star_trivial, submatrix_apply,
            Matrix.sub_apply, vecMulVec_apply] at h'
          simp only [wt, h']
          ring
    · intro i j hij
      cases i using Fin.cases
      · exact (Fin.not_lt_zero j hij).elim
      case succ i =>
        cases j using Fin.cases
        · exact ws i
        case succ j => exact tri i j (Fin.succ_lt_succ_iff.mp hij)
end Ferrers

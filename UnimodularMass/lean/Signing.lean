import Mathlib.LinearAlgebra.Matrix.Determinant.TotallyUnimodular
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The sufficiency direction of the Ghouila-Houri signing criterion. -/
open Matrix Finset
namespace Mass
variable {ι κ : Type} [Fintype κ]

def Signs (A : Matrix ι κ ℤ) : Prop :=
  ∀ s : κ → Prop, ∃ x : κ → ℤ,
    (∀ i, |x i| ≤ 1 ∧ (x i ≠ 0 ↔ s i)) ∧ ∀ j, |(A *ᵥ x) j| ≤ 1

private theorem signsMinor {A : Matrix ι κ ℤ} (h : Signs A) {n : ℕ}
    (f : Fin n → ι) {g : Fin n → κ} (hg : Function.Injective g) :
    Signs (A.submatrix f g) := by
  classical
  intro s
  obtain ⟨x,hx,ha⟩ := h (fun i => ∃ j, g j = i ∧ s j)
  refine ⟨x ∘ g, fun i => ?_, fun j => ?_⟩
  · simpa [hg.eq_iff] using hx (g i)
  · have e : ((A.submatrix f g) *ᵥ (x ∘ g)) j = (A *ᵥ x) (f j) := by
      simp only [mulVec,dotProduct,submatrix_apply,Function.comp_apply]
      rw [← sum_image (f := fun i => A (f j) i * x i) hg.injOn]
      apply sum_subset (subset_univ _)
      intro i _ hi
      have z : x i = 0 := by
        by_contra ne
        obtain ⟨k,e,_⟩ := (hx i).2.mp ne
        exact hi (mem_image.mpr ⟨k,mem_univ _,e⟩)
      rw [z,mul_zero]
    rw [e]
    exact ha _

private theorem smallDet (A : Matrix ι κ ℤ) (h : Signs A)
    (n : ℕ) (f : Fin n → ι) (g : Fin n → κ) (hf : Function.Injective f)
    (hg : Function.Injective g) : |(A.submatrix f g).det| ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    let B := A.submatrix f g
    let c (i) := B.adjugate i 0
    have small (i) : |c i| ≤ 1 := by
      simp only [c,adjugate_fin_succ_eq_det_submatrix,abs_mul,abs_pow,abs_neg,
        abs_one,one_pow,one_mul,B,submatrix_submatrix]
      exact ih _ _ (hf.comp (Fin.succAbove_right_injective))
        (hg.comp (Fin.succAbove_right_injective))
    obtain ⟨x,hx,H⟩ := signsMinor h f hg (fun i => c i ≠ 0)
    have col (i) : (B *ᵥ c) i = if i = 0 then B.det else 0 := by
      change (B * B.adjugate) i 0 = _
      rw [mul_adjugate,Matrix.smul_apply,one_apply]
      simp
    have van (i) (hi : i ≠ 0) : (B *ᵥ x) i = 0 := by
      have two : 2 ∣ (B *ᵥ x) i - (B *ᵥ c) i := by
        rw [← Pi.sub_apply,← mulVec_sub]
        simp only [mulVec,dotProduct]
        apply dvd_sum
        intro j _
        apply dvd_mul_of_dvd_right
        rw [Pi.sub_apply]
        have a := hx j
        simp only [abs_le] at a
        have b := abs_le.mp (small j)
        omega
      rw [col, if_neg hi] at two
      have e : |(B *ᵥ x) i| ≤ 1 := H i
      rw [abs_le] at e
      omega
    by_cases z : B.det = 0
    · change |B.det| ≤ 1
      simp [z]
    obtain ⟨j,hj⟩ : ∃ j, c j ≠ 0 := by
      by_contra! hn
      have e := col 0
      simp [mulVec,dotProduct,hn] at e
      exact z e.symm
    have eq : B.det * x j = c j * (B *ᵥ x) 0 := by
      have e := congrFun (mulVec_mulVec x B.adjugate B) j
      rw [adjugate_mul,smul_mulVec,one_mulVec,Pi.smul_apply,smul_eq_mul] at e
      rw [← e]
      change ∑ i, B.adjugate j i * (B *ᵥ x) i = _
      rw [Fintype.sum_eq_single (0 : Fin (n+1)) (fun i hi => by rw [van i hi,mul_zero])]
    have a : |x j| = 1 := by
      have := hx j
      rw [abs_eq_max_neg]
      simp only [abs_le] at this
      omega
    have e := congrArg abs eq
    rw [abs_mul,abs_mul,a,mul_one] at e
    exact e.le.trans (mul_le_one₀ (small j) (abs_nonneg _) (H 0))

theorem Signs.tu {A : Matrix ι κ ℤ} (h : Signs A) : A.IsTotallyUnimodular := by
  intro n f g hf hg
  have a := abs_le.mp (smallDet A h n f g hf hg)
  have b : (A.submatrix f g).det = 0 ∨ (A.submatrix f g).det = 1 ∨
      (A.submatrix f g).det = -1 := by omega
  rcases b with z|z|z
  · exact ⟨.zero,z.symm⟩
  · exact ⟨.pos,z.symm⟩
  · exact ⟨.neg,z.symm⟩

end Mass

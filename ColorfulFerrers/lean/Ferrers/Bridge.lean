import Ferrers.Null

open Matrix Finset Module
open scoped Classical
noncomputable section
namespace Ferrers
variable {R X : Type} [Fintype R] [DecidableEq R] [Fintype X] [DecidableEq X]

omit [DecidableEq X] in
theorem rows_pos (A : Matrix R X ℝ) (ha : Function.Surjective A.mulVec) :
    0 < (A * Aᵀ).det := by
  obtain ⟨B,hb⟩ := mulVec_surjective_iff_exists_right_inverse.mp ha
  have inj : Function.Injective (fun v => v ᵥ* A) := by
    intro x y eq
    have h := congrArg (fun v => v ᵥ* B) eq
    simpa [vecMul_vecMul,hb] using h
  simpa [conjTranspose_eq_transpose_of_trivial] using
    (PosDef.mul_conjTranspose_self A inj).det_pos

theorem complementary (A : Matrix R X ℝ) (ha : Function.Surjective A.mulVec)
    (K : Matrix X X ℝ) (symm : Kᵀ = K) (vanish : A * K = 0)
    (fix : ∀ f, A *ᵥ f = 0 → K *ᵥ f = f) :
    K = 1 - Aᵀ * (A * Aᵀ)⁻¹ * A := by
  let N := 1 - Aᵀ * (A * Aᵀ)⁻¹ * A
  have an : A * N = 0 := by
    unfold N
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (rows_pos A ha).ne'),Matrix.one_mul,sub_self]
  have kn : K * N = N := by
    ext i j
    have h := fix (N.col j) (show (A*N).col j = 0 by rw [an];rfl)
    exact congrFun h i
  have he := congrArg Matrix.transpose vanish
  rw [transpose_mul, symm, transpose_zero] at he
  unfold N at kn
  rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    he, Matrix.zero_mul, Matrix.zero_mul, sub_zero] at kn
  exact kn

theorem removal (A : Matrix R X ℝ) (ha : Function.Surjective A.mulVec)
    (T : Finset X) (B : Matrix R R ℝ)
    (hB : B = A * Aᵀ - (A.submatrix id (fun x : T => x.val)) *
      (A.submatrix id (fun x : T => x.val))ᵀ) :
    B.det = (A * Aᵀ).det * (cut (1 - Aᵀ * (A * Aᵀ)⁻¹ * A) T).det := by
  let G := A * Aᵀ
  let C := A.submatrix id (fun x : T => x.val)
  have ht : B = G * (1 - (G⁻¹ * C) * Cᵀ) := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (rows_pos A ha).ne'),Matrix.one_mul]
    exact hB
  have eq : 1 - Cᵀ * (G⁻¹ * C) = cut (1 - Aᵀ * (A * Aᵀ)⁻¹ * A) T := by
    rw [← Matrix.mul_assoc]
    ext i j
    change (1 : Matrix T T ℝ) i j - _ =
      (1 : Matrix X X ℝ) i.val j.val - _
    rw [one_apply, one_apply]
    simp only [Subtype.val_inj]
    rfl
  rw [ht,det_mul,det_one_sub_mul_comm,eq]

variable {I : Type} [Fintype I] [DecidableEq I] {V : I → Type}
 [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] [∀ i, Nonempty (V i)]
 (b : Basis R ℤ (lattice V))

theorem kernel_projection (p : Law V) (h : ∀ i, ∑ a, p.p i a = 1) :
    p.gram univ id = 1 - (scaled b p)ᵀ * (scaled b p * (scaled b p)ᵀ)⁻¹ * scaled b p := by
  apply complementary _ (scaled_surjective b p)
  · exact (conjTranspose_eq_transpose_of_trivial _).symm.trans
      (p.gram_psd univ id).isHermitian.eq
  · ext x y
    have he := (balanced_iff b p _).mpr (kernel_cols p h y)
    exact congrFun he x
  · intro f hf
    exact kernel_fixes p f ((balanced_iff b p f).mp hf)

omit [Fintype R] [DecidableEq R] [∀ i, Nonempty (V i)] in
theorem delete_cols (P : Rel V) (A : Matrix R (Point V) ℝ) :
    A * select P * Aᵀ = A * Aᵀ -
    A.submatrix id (fun x : univ.filter P => x.val) *
      (A.submatrix id (fun x : univ.filter P => x.val))ᵀ := by
  ext i j
  rw [Matrix.sub_apply, Matrix.mul_apply,Matrix.mul_apply,Matrix.mul_apply]
  simp only [select,mul_diagonal,transpose_apply,submatrix_apply,id_eq]
  rw [sum_coe_sort (univ.filter P) (fun x => A i x * A j x), sum_filter,← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : P x <;> simp [h]

variable (w : ∀ i, V i → ℝ) (hw : ∀ i a, 0 < w i a)

include b in
theorem mass_formula (o : Point V) (P : Rel V) :
    mass w P / mass w (fun _ => False) = minor (normal w hw) o univ P := by
  let p := normal w hw
  let A := scaled b p
  have tot (i : I) : ∑ a, p.p i a = 1 := by
    simp only [p,normal,← sum_div]
    exact div_self (sum_pos (fun a _ => hw i a) univ_nonempty).ne'
  have eq : select (V := V) (fun _ => False) = 1 := by
    unfold select
    simp
  have ha := scaled_surjective b p
  have hc : 0 < ∏ i, ∑ a, w i a :=
    prod_pos fun _ _ => sum_pos (fun _ _ => hw _ _) univ_nonempty
  rw [mass_det b w hw,mass_det b w hw,eq,Matrix.mul_one,
    removal A ha (univ.filter P) _ (delete_cols P A),
    ← kernel_projection b p tot, ← mul_assoc, mul_div_cancel_left₀ _
      (mul_pos (pow_pos hc _) (rows_pos A ha)).ne']
  unfold minor
  rw [grid_full]
  rfl

include hw in
theorem mass_positive : 0 < mass w (fun _ => False) := by
  let b := Module.Free.chooseBasis ℤ (lattice V)
  have eq : select (V := V) (fun _ => False) = 1 := by simp [select]
  rw [mass_det b w hw,eq,Matrix.mul_one]
  exact mul_pos (pow_pos (prod_pos fun i _ => sum_pos (fun a _ => hw i a) univ_nonempty) _)
    (rows_pos _ (scaled_surjective _ _))

theorem bridge (o : Point V) (P : Rel V) :
    mass w P / mass w (fun _ => False) = minor (normal w hw) o univ P := by
  let b := Module.Free.chooseBasis ℤ (lattice V)
  exact mass_formula b w hw o P

theorem weighted_bound (o : Point V) (P : Rel V) :
    mass w P / mass w (fun _ => False) ≤ density (normal w hw) o univ P :=
  (bridge w hw o P).trans_le (minor_density w hw o P)
end Ferrers

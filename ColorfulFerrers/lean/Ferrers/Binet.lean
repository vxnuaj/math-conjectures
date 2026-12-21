import Ferrers.Kernel

open Matrix Finset Function
noncomputable section
namespace Ferrers
variable {R X : Type} [Fintype R] [DecidableEq R] [Fintype X] [DecidableEq X]

omit [DecidableEq X] in
theorem expand_rect (A : Matrix R X ℝ) (B : Matrix X R ℝ) :
    (A * B).det = ∑ f : R → X, (∏ i, B (f i) i) * (A.submatrix id f).det := by
  have h (σ : Equiv.Perm R) :
      ∏ i, (A * B) (σ i) i = ∑ f : R → X, ∏ i, A (σ i) (f i) * B (f i) i := by
    exact Fintype.prod_sum fun i x => A (σ i) x * B x i
  rw [det_apply']
  simp_rw [h, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun f _ => ?_
  rw [det_apply',mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  simp only [submatrix_apply, id_eq, prod_mul_distrib]
  ring

def weigh (A : Matrix R X ℝ) (w : X → ℝ) : Matrix R R ℝ :=
  A * (diagonal w * Aᵀ)

def mask (T : Finset X) (w : X → ℝ) := fun x => if x ∈ T then w x else 0

theorem weigh_expand (A : Matrix R X ℝ) (w : X → ℝ) :
    (weigh A w).det = ∑ f : R → X, (∏ i, w (f i)) *
      ((∏ i, A i (f i)) * (A.submatrix id f).det) := by
  simp only [weigh, expand_rect, diagonal_mul, transpose_apply, prod_mul_distrib, mul_assoc]

theorem masked_binet (A : Matrix R X ℝ) (w : X → ℝ) :
    (weigh A w).det = ∑ T : Finset X, if T.card = Fintype.card R then
      (weigh A (mask T w)).det else 0 := by
  rw [← sum_filter, weigh_expand]
  simp_rw [weigh_expand]
  rw [sum_comm (s := univ.filter (fun T : Finset X => T.card = Fintype.card R))]
  refine sum_congr rfl fun f _ => ?_
  by_cases hf : Injective f
  · let U := univ.image f
    have hu : U.card = Fintype.card R := card_image_of_injective _ hf
    rw [sum_eq_single U]
    · simp [mask,U]
    · intro T ht hne
      have lt : ¬U ⊆ T := fun le => hne (eq_of_subset_of_card_le le
        ((mem_filter.mp ht).2.le.trans hu.ge)).symm
      obtain ⟨x,hx,hout⟩ := not_subset.mp lt
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      rw [prod_eq_zero (mem_univ i) (by simp [mask,hout]),zero_mul]
    · simp [hu]
  · unfold Injective at hf
    push Not at hf
    obtain ⟨i,j,eq,ne⟩ := hf
    have hz : (A.submatrix id f).det = 0 :=
      det_zero_of_column_eq ne (by intro a; simp [eq])
    simp [hz]

theorem weigh_cut (A : Matrix R X ℝ) (w : X → ℝ) (T : Finset X)
    (e : R ≃ T) :
    (weigh A (mask T w)).det =
      (A.submatrix id (fun i => (e i).val)).det ^ 2 * ∏ x ∈ T, w x := by
  let C := A.submatrix id (fun i => (e i).val)
  have eq : weigh A (mask T w) = C * diagonal (fun i => w (e i).val) * Cᵀ := by
    ext a b
    rw [weigh, Matrix.mul_apply, Matrix.mul_apply]
    simp only [diagonal_mul, mul_diagonal, transpose_apply,
      C, submatrix_apply, id_eq, mask]
    rw [e.sum_comp (fun x : T => A a x.val * w x.val * A b x.val),sum_coe_sort T (fun x => A a x * w x * A b x)]
    simp only [ite_mul, mul_ite, zero_mul, mul_zero, ← sum_filter, filter_mem_eq_inter,
      univ_inter, mul_assoc]
  rw [eq,det_mul,det_mul,det_diagonal,det_transpose,e.prod_comp (fun x : T => w x.val),
    prod_coe_sort]
  unfold C
  ring
end Ferrers

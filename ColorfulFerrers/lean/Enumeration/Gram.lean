import Enumeration.Dimension

/-!
# The complementary Gram determinant

On the nondistinguished tuples, the projection Gram matrix is a tensor of
one-color principal submatrices. Splitting off a color gives an exact
determinant recurrence. This proof also applies to empty factors.
-/

open Matrix Finset
open scoped Classical Kronecker
noncomputable section
namespace Ferrers.Enumeration
variable {I : Type} [Fintype I] [DecidableEq I] {V : I → Type}
  [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

theorem split_exponent (f : I → ℕ) (i : I) (j : {j // j ≠ i}) :
    (∏ k ∈ univ.erase j.val, f k) =
      f i * ∏ k ∈ univ.erase j, f k.val := by
  have h {J : Type} [Fintype J] [DecidableEq J] (g : J → ℕ) (a : J) :
      (∏ k ∈ univ.erase a, g k) = ∏ k, if k = a then 1 else g k := by
    rw [← prod_erase univ (f := fun k => if k = a then 1 else g k) (a := a) (by simp)]
    exact prod_congr rfl fun k hk => (if_neg (mem_erase.mp hk).1).symm
  rw [h, prod_split i, if_neg (Ne.symm j.property), h]
  simp only [Subtype.val_inj]

def tensor (A : ∀ i, Matrix (V i) (V i) ℝ) : Matrix (Point V) (Point V) ℝ :=
  Matrix.of fun x y => ∏ i, A i (x i) (y i)

abbrev Rest (V : I → Type) (i : I) (j : {j // j ≠ i}) := V j.val

def tail (A : ∀ i, Matrix (V i) (V i) ℝ) (i : I) :
    ∀ j, Matrix (Rest V i j) (Rest V i j) ℝ := fun j => A j.val

omit [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] in
theorem tensor_split (A : ∀ i, Matrix (V i) (V i) ℝ) (i : I) :
    (tensor A).submatrix (Equiv.piSplitAt i V).symm (Equiv.piSplitAt i V).symm =
      A i ⊗ₖ tensor (tail A i) := by
  let e := Equiv.piSplitAt i V
  have fst (x) : e.symm x i = x.1 := congrArg Prod.fst (e.apply_symm_apply x)
  have snd (x) (j : {j // j ≠ i}) : e.symm x j.val = x.2 j :=
    congrFun (congrArg Prod.snd (e.apply_symm_apply x)) j
  ext x y
  change (∏ j, A j (e.symm x j) (e.symm y j)) =
    A i x.1 y.1 * ∏ j : {j // j ≠ i}, A j.val (x.2 j) (y.2 j)
  rw [prod_split i, fst, fst]
  congr 1
  exact prod_congr rfl fun j _ => by rw [snd x j, snd y j]

theorem tensor_recurrence (A : ∀ i, Matrix (V i) (V i) ℝ) (i : I) :
    (tensor A).det = (A i).det ^ (∏ j ∈ univ.erase i, Fintype.card (V j)) *
      (tensor (tail A i)).det ^ Fintype.card (V i) := by
  rw [← det_submatrix_equiv_self (Equiv.piSplitAt i V).symm, tensor_split, det_kronecker,
    Fintype.card_pi, ← prod_others i]

theorem tensor_det (A : ∀ i, Matrix (V i) (V i) ℝ) :
    (tensor A).det =
      ∏ i, (A i).det ^ (∏ j ∈ univ.erase i, Fintype.card (V j)) := by
  induction h : Fintype.card I using Nat.strong_induction_on generalizing I with
  | h n ih =>
    cases isEmpty_or_nonempty I with
    | inl hI =>
      have eq : tensor A = 1 := by
        ext x y
        rw [Subsingleton.elim x y, one_apply_eq]
        simp [tensor]
      rw [eq, det_one]
      simp
    | inr hI =>
      obtain ⟨i⟩ := hI
      have lt : Fintype.card {j // j ≠ i} < n := by
        rw [← h]
        exact Fintype.card_subtype_lt (x := i) (by simp)
      rw [tensor_recurrence A i, ih _ lt (tail A i) rfl, prod_split i, ← prod_pow]
      congr 1
      refine prod_congr rfl fun j _ => ?_
      rw [← pow_mul, split_exponent _ i j, Nat.mul_comm]
      rfl

variable (o : Point V) (p : Law V)

def factor (i : I) : Matrix (Other o i) (Other o i) ℝ :=
  Matrix.of fun a b => p.entry i a.val b.val

omit [Fintype I] [DecidableEq I] in
theorem factor_det (h : ∀ i, ∑ a, p.p i a = 1) (i : I) :
    (factor o p i).det = p.p i (o i) := by
  let u : Matrix (Other o i) Unit ℝ := Matrix.of fun a _ => Real.sqrt (p.p i a.val)
  have eq : factor o p i = 1 - u * uᵀ := by
    ext a b
    simp [factor, Law.entry, Matrix.mul_apply, one_apply, Subtype.val_inj, u]
  have rest : (∑ a : Other o i, p.p i a.val) + p.p i (o i) = 1 := by
    rw [← sum_subtype (univ.erase (o i)) (fun _ => by simp) (p.p i),
      sum_erase_add _ _ (mem_univ _), h]
  rw [eq, det_one_sub_mul_comm, det_unique, Matrix.sub_apply, one_apply_eq, Matrix.mul_apply]
  simp only [u, transpose_apply, of_apply, ← sq, Real.sq_sqrt (p.pos i _).le]
  exact sub_eq_of_eq_add' rest.symm

/-- Identifying the principal submatrix by the same equivalence on both
indices preserves its determinant. -/
theorem interior_gram :
    minor p o univ (interior o) = (tensor (factor o p)).det := by
  unfold minor
  rw [grid_full]
  let e := interiorEquiv o
  erw [← det_submatrix_equiv_self e]
  rfl

/-- The one-coordinate Gram recurrence. Its first exponent is the
number of tuples avoiding the distinguished labels in all other colors. -/
theorem gram_recurrence (h : ∀ i, ∑ a, p.p i a = 1) (i : I) :
    minor p o univ (interior o) =
      p.p i (o i) ^ (∏ j ∈ univ.erase i, (Fintype.card (V j) - 1)) *
        (tensor (tail (factor o p) i)).det ^ (Fintype.card (V i) - 1) := by
  rw [interior_gram, tensor_recurrence _ i, factor_det o p h]
  simp only [other_card]

theorem interior_det (h : ∀ i, ∑ a, p.p i a = 1) :
    minor p o univ (interior o) =
      ∏ i, p.p i (o i) ^ (∏ j ∈ univ.erase i, (Fintype.card (V j) - 1)) := by
  rw [interior_gram, tensor_det]
  simp only [factor_det o p h, other_card]

end Ferrers.Enumeration

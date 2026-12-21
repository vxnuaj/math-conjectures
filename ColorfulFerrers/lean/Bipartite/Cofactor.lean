import Bipartite.Laplacian

/-! The matrix-tree theorem for arbitrary bipartite graphs with product edge
    weights. The proof uses Cauchy–Binet in integral root coordinates. -/

noncomputable section
open Finset Matrix Sum
open scoped Classical
namespace Ferrers.Bipartite
variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

theorem laplacian_entry (x : A → ℝ) (y : B → ℝ) (E : Finset (A × B))
    (u v : A ⊕ B) :
    laplacian x y E u v =
      ∑ a, ∑ b, incidence u a b * ((if (a,b) ∈ E then x a * y b else 0) * incidence v a b) := by
  have ll (a c : A) : ¬ (graph E).Adj (inl a) (inl c) := id
  have rr (b d : B) : ¬ (graph E).Adj (inr b) (inr d) := id
  have lr (a : A) (b : B) : (graph E).Adj (inl a) (inr b) ↔ (a,b) ∈ E := Iff.rfl
  have rl (b : B) (a : A) : (graph E).Adj (inr b) (inl a) ↔ (a,b) ∈ E := Iff.rfl
  rcases u with i|j <;> rcases v with k|l <;>
    simp [laplacian, scaledLap, diagonal_apply, adjacency, ll, rr, lr, rl, incidence,
      neighborMass, leftMass, rightMass, sum_filter, ite_mul, mul_ite]
  · by_cases h : i = k <;> simp [h, mul_sum, mul_ite]
  · rw [sum_eq_single_of_mem i (mem_univ _)]
    · simp
    · exact fun a _ h => by simp [Ne.symm h]
  · rw [sum_eq_single_of_mem j (mem_univ _)]
    · by_cases h : (k,j) ∈ E <;> simp [h,mul_comm]
    · exact fun b _ h => by simp [Ne.symm h]
  · by_cases h : j = l
    · subst l
      simp only [if_true, mul_sum, mul_ite, ← sum_neg_distrib]
      refine sum_congr rfl fun a _ => ?_
      by_cases hf : (a,j) ∈ E <;> simp [hf, mul_comm]
    · simp [h]

omit [Fintype A] [Fintype B] in
theorem face_value (x : A → ℝ) (y : B → ℝ) (E : Finset (A × B)) (a : A) (b : B) :
    face (weight x y) (omitted E) (points A B (a,b)) =
      if (a,b) ∈ E then x a * y b else 0 := by
  unfold face
  rw [Fintype.prod_bool,mul_comm]
  simp [weight, omitted]

variable [Nonempty A] [Nonempty B]

theorem laplacian_gram (x : A → ℝ) (y : B → ℝ) (E : Finset (A × B)) (r : A ⊕ B) :
    (laplacian x y E).submatrix (Subtype.val : Others r → A ⊕ B) Subtype.val =
      weigh (realify ℝ (coords (rootBasis r))) (face (weight x y) (omitted E)) := by
  ext i j
  rw [submatrix_apply, laplacian_entry, weigh, Matrix.mul_apply, ← (points A B).sum_comp,
    Fintype.sum_prod_type]
  simp only [diagonal_mul, transpose_apply, coords_vertex, face_value]

theorem tree_cofactor (x : A → ℝ) (y : B → ℝ) (E : Finset (A × B)) (r : A ⊕ B) :
    cofactor r (laplacian x y E) = treeSum x y E := by
  rw [cofactor, laplacian_gram, ← tree_expansion, mass_eq]

theorem cofactor_scale (x : A → ℝ) (y : B → ℝ) (E : Finset (A × B))
    (r : A ⊕ B) (d f : A ⊕ B → ℝ) (h : ∀ i, d i * f i * Sum.elim x y i = 1) :
    cofactor r (diagonal d * laplacian x y E * diagonal f) = Sum.elim x y r * poly x y E := by
  let M := laplacian x y E
  let p : Others r → A ⊕ B := Subtype.val
  have hs : (diagonal d * M * diagonal f).submatrix p p =
      diagonal (d ∘ p) * M.submatrix p p * diagonal (f ∘ p) := by
    ext
    simp only [submatrix_apply, mul_diagonal, diagonal_mul, Function.comp_apply]
  have hd : cofactor r (diagonal d * M * diagonal f) =
      ((∏ i : Others r, d i.val * f i.val) * cofactor r M) := by
    unfold cofactor
    rw [hs, det_mul, det_mul, det_diagonal, det_diagonal, prod_mul_distrib]
    simp only [p,Function.comp_apply]
    ring
  have hall : (∏ a, x a) * (∏ b, y b) =
      Sum.elim x y r * ∏ i : Others r, Sum.elim x y i.val :=
    (Fintype.prod_sum_type (Sum.elim x y)).symm.trans (Fintype.prod_eq_mul_prod_subtype_ne _ r)
  have cancel : (∏ i : Others r, d i.val * f i.val) *
      (∏ i : Others r, Sum.elim x y i.val) = 1 := by
    rw [← prod_mul_distrib]
    exact prod_eq_one fun i _ => h _
  rw [hd, show cofactor r M = _ from tree_cofactor x y E r, treeSum_poly, hall]
  linear_combination Sum.elim x y r * poly x y E * cancel

theorem scaled_cofactor (x : A → ℝ) (y : B → ℝ) (E : Finset (A × B)) (r : A ⊕ B)
    (hx : ∀ a, 0 < x a) (hy : ∀ b, 0 < y b) :
    cofactor r (scaledLap x y E) = Sum.elim x y r * poly x y E := by
  let z := Sum.elim x y
  have hz (v : A ⊕ B) : 0 < z v := by cases v; apply hx; apply hy
  have h : diagonal (fun i => (z i)⁻¹) * laplacian x y E * diagonal (fun _ => 1) =
      scaledLap x y E := by
    ext i j
    simp only [laplacian, mul_diagonal, diagonal_mul, mul_one]
    exact inv_mul_cancel_left₀ (hz i).ne' _
  rw [← h, cofactor_scale]
  exact fun i => by rw [mul_one]; exact inv_mul_cancel₀ (hz i).ne'

/-- On normalized class indicators the Laplacian has matrix
    `Z^(-1/2) L Z^(-1/2)` for `Z` the diagonal vertex weights. -/
def compressedLap (x : A → ℝ) (y : B → ℝ) (E : Finset (A × B)) :=
  let d := diagonal fun v => (Real.sqrt (Sum.elim x y v))⁻¹
  d * laplacian x y E * d

theorem compressed_cofactor (x : A → ℝ) (y : B → ℝ) (E : Finset (A × B)) (r : A ⊕ B)
    (hx : ∀ a, 0 < x a) (hy : ∀ b, 0 < y b) :
    cofactor r (compressedLap x y E) = Sum.elim x y r * poly x y E := by
  apply cofactor_scale
  intro v
  have hv : 0 < Sum.elim x y v := by cases v; apply hx; apply hy
  rw [← mul_inv, ← sq, Real.sq_sqrt hv.le, inv_mul_cancel₀ hv.ne']

end Ferrers.Bipartite

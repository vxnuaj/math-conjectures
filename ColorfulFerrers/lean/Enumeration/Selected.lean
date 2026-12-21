import Enumeration.Complete

/-!
# Selected-row normalization

The same basis also identifies the determinant of the selected ridge Gram
matrix with complete mass. Its recurrence follows from splitting the
color product. No further normalization constant is present.
-/

open Matrix Finset Module Function
open scoped Classical
noncomputable section
namespace Ferrers.Enumeration
variable {I : Type} [Fintype I] [DecidableEq I] {V : I → Type}
  [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] (o : Point V)

/-- The distinguished columns as a basis of the actual image lattice. -/
def shellBasis : Basis (shell o) ℤ (lattice V) :=
  (Basis.span (shell_independent o ℤ)).map (LinearEquiv.ofEq _ _ (by
    have h := shell_span o ℤ
    rw [Set.image_eq_range] at h
    exact h))

theorem shellBasis_apply (x : shell o) : shellBasis o x = generator x.val := by
  rw [shellBasis, Basis.map_apply, Basis.span_apply]
  rfl

def selected (u : I → ℕ) := (boundary V ℝ).submatrix (chosenRidge o u) id

theorem selected_coords (u : I → ℕ) :
    selected o u = chosenMinor o u ℝ * realify ℝ (coords (shellBasis o)) := by
  have h : (realify ℝ (inclusion (shellBasis o))).submatrix (chosenRidge o u) id =
      chosenMinor o u ℝ := by
    ext x y
    simp [realify, inclusion, shellBasis_apply, generator, chosenMinor, Ferrers.col]
  rw [← h, selected, ← reassemble (shellBasis o) ℝ]
  rfl

/-- The row Gram determinant, also with vertex weights or omitted columns. -/
theorem selected_det (u : I → ℕ) (hu : Injective u)
    (w : ∀ i, V i → ℝ) (P : Rel V) :
    (weigh (selected o u) (face w P)).det = mass w P := by
  rw [tree_expansion (shellBasis o), selected_coords, weigh, transpose_mul,
    Matrix.mul_assoc, ← Matrix.mul_assoc (diagonal _), ← Matrix.mul_assoc _ _ (chosenMinor o u ℝ)ᵀ,
    det_mul, det_mul, det_transpose, chosen_det o u hu, mul_one, one_mul]
  rfl

def selectedGram (u : I → ℕ) := selected o u * (selected o u)ᵀ

theorem gram_mass (u : I → ℕ) (hu : Injective u) :
    (selectedGram o u).det = mass (V := V) (fun _ _ => 1) (fun _ => False) := by
  rw [← selected_det o u hu, weigh]
  have h : face (V := V) (fun _ _ => 1) (fun _ => False) = fun _ => 1 := by
    funext x; simp [face]
  rw [h, diagonal_one, Matrix.one_mul]
  rfl

variable [∀ i, Nonempty (V i)]

/-- The exponent is exactly the number of remaining tuples minus the rank
of their complete boundary. -/
theorem mass_recurrence (i : I) :
    mass (V := V) (fun _ _ => 1) (fun _ => False) =
    (Fintype.card (V i) : ℝ) ^
      (Fintype.card (Point (Rest V i)) -
        finrank ℚ (Submodule.span ℚ (Set.range (Ferrers.col (V := Rest V i) ℚ)))) *
    mass (V := Rest V i) (fun _ _ => 1) (fun _ => False) ^ (Fintype.card (V i) - 1) := by
  let y : Point (Rest V i) := fun j => Classical.arbitrary (V j.val)
  have h : (∏ j, (Fintype.card (Rest V i j) - 1)) ≤ Fintype.card (Point (Rest V i)) := by
    rw [Fintype.card_pi]
    exact prod_le_prod' fun _ _ => Nat.sub_le _ _
  rw [complete_mass, complete_mass, boundary_rank y, Nat.sub_sub_self h,
    prod_split i, ← prod_pow, ← prod_others i]
  congr 1
  refine prod_congr rfl fun j _ => ?_
  rw [← pow_mul, split_exponent _ i j, Nat.mul_comm]

theorem selected_recurrence (u : I → ℕ) (hu : Injective u) (i : I) :
    (selectedGram o u).det =
      (Fintype.card (V i) : ℝ) ^
        (Fintype.card (Point (Rest V i)) -
          finrank ℚ (Submodule.span ℚ (Set.range (Ferrers.col (V := Rest V i) ℚ)))) *
      (selectedGram (V := Rest V i) (fun j => o j.val) (fun j => u j.val)).det ^
        (Fintype.card (V i) - 1) := by
  rw [gram_mass o u hu, gram_mass _ _ (fun _ _ h => Subtype.ext (hu h))]
  exact mass_recurrence i

theorem singleton_mass (i : I) (hi : Fintype.card (V i) = 1) :
    mass (V := V) (fun _ _ => 1) (fun _ => False) = 1 := by
  rw [mass_recurrence i, hi, Nat.cast_one, one_pow, Nat.sub_self, pow_zero, mul_one]

end Ferrers.Enumeration

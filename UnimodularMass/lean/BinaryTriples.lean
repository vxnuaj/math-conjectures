import InteriorDimension
import Growth
noncomputable section
open Finset Real Matrix
open scoped Matrix
namespace Mass.Triples
variable {k : ℕ}

abbrev All (k : ℕ) := Col k ⊕ Row k
abbrev rows (k : ℕ) := Fintype.card (Row k)
abbrev width (k : ℕ) := Fintype.card (All k)
def er (k : ℕ) := (Fintype.equivFin (Row k)).symm
def ec (k : ℕ) := (Fintype.equivFin (All k)).symm

def A (k : ℕ) : Mat (rows k) (width k) := (M k).submatrix (er k) (ec k)
def b (k : ℕ) (d t : ℤ) : Vec (rows k) := rhs k d t ∘ er k

theorem binaryTU (k : ℕ) : (A k).IsTotallyUnimodular :=
  (matrixTU k).submatrix _ _

theorem rowsEq (k : ℕ) : rows k = 6*k+1 := by
  simp [rows,Row,Nat.mul_comm]

theorem widthEq (k : ℕ) : width k = (2*k+2) + (6*k+1) := by
  simp [width,All,Row,Col]
  omega

theorem equation (x : Vec (width k)) (d t : ℤ) :
    A k *ᵥ x = b k d t ↔ M k *ᵥ (x ∘ (ec k).symm) = rhs k d t := by
  rw [A,b,submatrix_mulVec_equiv]
  exact ⟨fun e => funext fun i => by simpa using congrFun e ((er k).symm i),
    fun e => by rw [e]⟩

theorem tripleRank (k : ℕ) : (liftA (A k)).rank = 6*k+1 := by
  let C := (M k).map (Int.cast : ℤ → ℝ)
  change (C.submatrix (er k) (ec k)).rank = _
  rw [rank_submatrix,← rowsEq]
  have e : C.submatrix id Sum.inr = 1 := by
    ext i j
    change (((1 : Matrix (Row k) (Row k) ℤ) i j : ℤ) : ℝ) = _
    simp [Matrix.one_apply]
  apply le_antisymm C.rank_le_card_height
  have a := C.rank_submatrix_le id Sum.inr
  rw [e,rank_one] at a
  exact a

/-- Every standard-form solution already lies in the binary cube. -/
theorem binary (hk : 0 < k) (d t : ℤ) (y : Sol k (rhs k d t)) : y.val ≤ 1 := by
  let x := y.val ∘ Sum.inl
  let u := y.val ∘ Sum.inr
  have e : M k *ᵥ y.val = rhs k d t := y.property.2
  unfold M at e; rw [fromCols_mulVec,one_mulVec] at e
  change B k *ᵥ x + u = _ at e
  have nn (i) : 0 ≤ u i := y.property.1 _
  have g := (feas hk x).mp ⟨fun i => y.property.1 _, (le_add_of_nonneg_right
    (show 0 ≤ u from nn)).trans e.le⟩
  have bounds (i : Fin k) :
      x (none,0) ≤ 1 ∧ x (none,1) ≤ 1 ∧ x (some i,0) ≤ 1 ∧ x (some i,1) ≤ 1 ∧
      u none ≤ 1 ∧ ∀ j : Fin 6, u (some (i,j)) ≤ 1 := by
    have a := g i
    simp only [admissible,vec] at a
    have h := congrFun e none
    have h' := fun j => congrFun e (some (i,j))
    simp only [Pi.add_apply,act0,act,rhs] at h h'
    have h0 := h' 0
    have h1 := h' 1
    have h2 := h' 2
    have h3 := h' 3
    have h4 := h' 4
    have h5 := h' 5
    simp [-neg_add_rev] at h0 h1 h2 h3 h4 h5
    have n := nn (some (i,2))
    have m := nn (some (i,5))
    refine ⟨by omega,by omega,by omega,by omega,by omega,fun j => ?_⟩
    fin_cases j <;> simp <;> omega
  rintro (⟨_|i,j⟩|_|⟨i,j⟩)
  · change x (none,j) ≤ 1
    have a := bounds ⟨0,hk⟩
    fin_cases j <;> simp <;> omega
  · change x (some i,j) ≤ 1
    have a := bounds i
    fin_cases j <;> simp <;> omega
  · exact (bounds ⟨0,hk⟩).2.2.2.2.1
  exact (bounds i).2.2.2.2.2 j

end Mass.Triples

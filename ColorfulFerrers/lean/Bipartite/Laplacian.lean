import Bipartite.Polynomial
import Bipartite.Lattice

/-! The weighted graph Laplacian and vertex replication. -/

noncomputable section
open Finset Matrix Sum
open scoped Classical
namespace Ferrers.Bipartite
variable {A B : Type}

abbrev Clones (r : A → ℕ) := Σ a, Fin (r a)

def original {r : A → ℕ} {s : B → ℕ} : Clones r ⊕ Clones s → A ⊕ B
  | .inl a => inl a.1
  | .inr b => inr b.1

/-- A principal cofactor. -/
def cofactor [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (r : A ⊕ B) (M : Matrix (A ⊕ B) (A ⊕ B) ℝ) : ℝ :=
  (M.submatrix (Subtype.val : Others r → A ⊕ B) Subtype.val).det

def adjacency (E : Finset (A × B)) : Matrix (A ⊕ B) (A ⊕ B) ℝ :=
  Matrix.of fun u v => if (graph E).Adj u v then 1 else 0

variable [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

def replicate (r : A → ℕ) (s : B → ℕ) (E : Finset (A × B)) :
    Finset (Clones r × Clones s) :=
  univ.filter fun e => (e.1.1, e.2.1) ∈ E

@[simp]
theorem mem_replicate {r : A → ℕ} {s : B → ℕ} {E : Finset (A × B)}
    {a : Clones r} {b : Clones s} : (a,b) ∈ replicate r s E ↔ (a.1,b.1) ∈ E := by
  simp [replicate]

def leftMass (y : B → ℝ) (E : Finset (A × B)) (a : A) : ℝ :=
  ∑ b ∈ univ.filter (fun b => (a,b) ∈ E), y b

def rightMass (x : A → ℝ) (E : Finset (A × B)) (b : B) : ℝ :=
  ∑ a ∈ univ.filter (fun a => (a,b) ∈ E), x a

/-- The sum of the weights of a vertex's neighbors. -/
def neighborMass (x : A → ℝ) (y : B → ℝ) (E : Finset (A × B)) : A ⊕ B → ℝ :=
  Sum.elim (leftMass y E) (rightMass x E)

/-- Row-scaled Laplacian. Its diagonal is the sum of neighbor weights. -/
def scaledLap (x : A → ℝ) (y : B → ℝ) (E : Finset (A × B)) :
    Matrix (A ⊕ B) (A ⊕ B) ℝ :=
  diagonal (neighborMass x y E) - adjacency E * diagonal (Sum.elim x y)

/-- Laplacian with edge weights equal to products of the two endpoint weights. -/
def laplacian (x : A → ℝ) (y : B → ℝ) (E : Finset (A × B)) :
    Matrix (A ⊕ B) (A ⊕ B) ℝ :=
  diagonal (Sum.elim x y) * scaledLap x y E

end Ferrers.Bipartite

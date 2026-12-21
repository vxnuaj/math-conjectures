import Ferrers.Trees
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-! A bipartite graph on a fixed, disjoint pair of vertex classes, with its
    edges and vertices identified with the points and ridges of a two-color grid. -/

noncomputable section
namespace Ferrers.Bipartite

/-- The row side has color `false` and the column side has color `true`. -/
abbrev Label (A B : Type) : Bool → Type
  | false => A
  | true => B

variable {A B : Type}

instance [Fintype A] [Fintype B] : ∀ i, Fintype (Label A B i)
  | false => ‹Fintype A›
  | true => ‹Fintype B›

instance [DecidableEq A] [DecidableEq B] : ∀ i, DecidableEq (Label A B i)
  | false => ‹DecidableEq A›
  | true => ‹DecidableEq B›

instance [Nonempty A] [Nonempty B] : ∀ i, Nonempty (Label A B i)
  | false => ‹Nonempty A›
  | true => ‹Nonempty B›

instance [Nontrivial A] [Nontrivial B] : ∀ i, Nontrivial (Label A B i)
  | false => ‹Nontrivial A›
  | true => ‹Nontrivial B›

def points (A B : Type) : (A × B) ≃ Point (Label A B) where
  toFun e
    | false => e.1
    | true => e.2
  invFun p := (p false, p true)
  left_inv _ := rfl
  right_inv _ := by funext i; cases i <;> rfl

@[simp]
theorem points_left (e : A × B) : points A B e false = e.1 := rfl
@[simp]
theorem points_right (e : A × B) : points A B e true = e.2 := rfl

def weight (x : A → ℝ) (y : B → ℝ) : ∀ i, Label A B i → ℝ
  | false => x
  | true => y

theorem weight_pos {x : A → ℝ} {y : B → ℝ} (hx : ∀ a, 0 < x a) (hy : ∀ b, 0 < y b) :
    ∀ i a, 0 < weight x y i a
  | false => hx
  | true => hy

/-- The predicate used by the colorful containment theorem records the complement. -/
def omitted (E : Finset (A × B)) (p : Point (Label A B)) : Prop := (p false, p true) ∉ E

theorem omitted_univ [Fintype A] [Fintype B] :
    omitted (Finset.univ : Finset (A × B)) = fun _ => False := by
  funext p
  exact propext (iff_false_intro fun h => h (Finset.mem_univ _))

/-- The full vertex type is kept even when some vertices are isolated. -/
def graph (E : Finset (A × B)) : SimpleGraph (A ⊕ B) where
  Adj
    | .inl a, .inr b => (a,b) ∈ E
    | .inr b, .inl a => (a,b) ∈ E
    | _, _ => False
  symm := by constructor; rintro (a|b) (c|d) <;> exact id
  loopless := by constructor; rintro (a|b) <;> exact id

end Ferrers.Bipartite

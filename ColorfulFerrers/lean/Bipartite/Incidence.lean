import Bipartite.Basic

/-! Recover signed vertex incidence from the unsigned colorful columns. -/

noncomputable section
open Finset Sum
namespace Ferrers.Bipartite
variable {A B : Type}

/-- A vertex corresponds to the ridge missing the opposite color. -/
def ridge (A B : Type) : (A ⊕ B) ≃ Ridge (Label A B) where
  toFun
    | .inl a => ⟨true, fun ⟨false,_⟩ => a⟩
    | .inr b => ⟨false, fun ⟨true,_⟩ => b⟩
  invFun
    | ⟨false,f⟩ => inr (f ⟨true, by decide⟩)
    | ⟨true,f⟩ => inl (f ⟨false, by decide⟩)
  left_inv v := by cases v <;> rfl
  right_inv := by
    rintro ⟨(_|_),f⟩
    · apply congrArg (Sigma.mk false)
      funext i
      rcases i with ⟨(_|_),h⟩
      · exact (h rfl).elim
      · rfl
    · apply congrArg (Sigma.mk true)
      funext i
      rcases i with ⟨(_|_),h⟩
      · rfl
      · exact (h rfl).elim

theorem line_true {p q : Point (Label A B)} :
    Law.line true p = Law.line true q ↔ p false = q false := by
  refine ⟨fun h => congrFun h ⟨false, by decide⟩, fun h => ?_⟩
  funext i
  rcases i with ⟨(_|_),hi⟩
  · exact h
  · exact (hi rfl).elim

theorem line_false {p q : Point (Label A B)} :
    Law.line false p = Law.line false q ↔ p true = q true := by
  refine ⟨fun h => congrFun h ⟨true, by decide⟩, fun h => ?_⟩
  funext i
  rcases i with ⟨(_|_),hi⟩
  · exact (hi rfl).elim
  · exact h

variable [DecidableEq A] [DecidableEq B]

/-- Relabel a set of ordinary edges as a set of facets. -/
def facets (A B : Type) : Finset (A × B) ≃ Finset (Point (Label A B)) :=
  (points A B).finsetCongr

variable (R : Type) [CommRing R]

def side : A ⊕ B → R
  | .inl _ => 1
  | .inr _ => -1

def vertex (v : A ⊕ B) : Ridge (Label A B) → R := Pi.single (ridge A B v) (side R v)

def evaluate (v : A ⊕ B) : (Ridge (Label A B) → R) →ₗ[R] R :=
  side R v • LinearMap.proj (ridge A B v)

theorem evaluate_vertex (v u : A ⊕ B) :
    evaluate R v (vertex R u) = if v = u then 1 else 0 := by
  change side R v * vertex R u (ridge A B v) = _
  simp only [vertex, Pi.single_apply, (ridge A B).injective.eq_iff]
  split
  · subst u
    cases v <;> simp [side]
  · simp

theorem col_vertex (a : A) (b : B) :
    col R (points A B (a,b)) =
      vertex R (inl a : A ⊕ B) - vertex R (inr b : A ⊕ B) := by
  funext i
  obtain ⟨v, rfl⟩ := (ridge A B).surjective i
  have hl (c : A) :
      Law.line (ridge A B (inl c)).1 (points A B (a,b)) = (ridge A B (inl c)).2 ↔ a = c := by
    have e : (ridge A B (inl c)).2 = Law.line true (points A B (c,b)) := by
      funext i
      rcases i with ⟨(_|_),hi⟩
      · rfl
      · exact (hi rfl).elim
    rw [e]
    exact line_true (p := points A B (a,b)) (q := points A B (c,b))
  have hr (d : B) :
      Law.line (ridge A B (inr d)).1 (points A B (a,b)) = (ridge A B (inr d)).2 ↔ b = d := by
    have e : (ridge A B (inr d)).2 = Law.line false (points A B (a,d)) := by
      funext i
      rcases i with ⟨(_|_),hi⟩
      · exact (hi rfl).elim
      · rfl
    rw [e]
    exact line_false (p := points A B (a,b)) (q := points A B (a,d))
  cases v with
  | inl c => simp [col, vertex, Pi.single_apply, hl, side, eq_comm]
  | inr d => simp [col, vertex, Pi.single_apply, hr, side, eq_comm]; split <;> simp

end Ferrers.Bipartite

import Ferrers.Consequences

/-! Color-shifted families and their line products. -/

noncomputable section
open Finset Function
namespace Ferrers.Restriction
variable {I : Type} [DecidableEq I] {V : I → Type} {s : Finset I} {P : Rel V}

/-- The slices in every active direction are totally ordered by inclusion. -/
def nested (s : Finset I) (P : Rel V) :=
  ∀ i ∈ s, ∀ a b : V i, atLabel i a P ≤ atLabel i b P ∨ atLabel i b P ≤ atLabel i a P

theorem nested_step (h : nested s P) (q : Bool) (i : I) (a b : V i) :
    nested (s.erase i) (step q i a b P) := by
  intro j hj c d
  obtain ⟨ne,hj⟩ := mem_erase.mp hj
  have pair (u v : V j) (le : atLabel j u P ≤ atLabel j v P) :
      atLabel j u (step q i a b P) ≤ atLabel j v (step q i a b P) := by
    intro x
    have h1 := le (update x i a)
    have h2 := le (update x i b)
    simp only [atLabel, update_comm ne.symm] at h1 h2
    cases q <;> simp only [atLabel, step, Bool.false_eq_true, ↓reduceIte]
    · exact Or.imp h1 h2
    · exact And.imp h1 h2
  exact (h j hj c d).imp (pair c d) (pair d c)

theorem nested_squares (h : nested s P) : Squares s P := by
  intro i j _ hj ne a b c d x
  have h1 := h j hj c d
  simp only [step, Bool.false_eq_true, ↓reduceIte, update_comm ne.symm]
  rcases h1 with h1 | h1
  · rintro ⟨ha,hb⟩
    exact Or.inr ⟨ha.elim (h1 (update x i a)) id, hb.elim (h1 (update x i b)) id⟩
  · rintro ⟨ha,hb⟩
    exact Or.inl ⟨ha.elim id (h1 (update x i a)), hb.elim id (h1 (update x i b))⟩

theorem nested_ample (h : nested s P) : Ample s P := by
  induction s using Finset.strongInductionOn generalizing P with
  | _ s ih =>
    refine ample_iff.mpr ⟨nested_squares h,?_⟩
    exact fun q i a b hi => ih _ (erase_ssubset hi) (nested_step h q i a b)

theorem nested_monotone [∀ i, LinearOrder (V i)] (h : Monotone P) : nested s P := by
  intro i _ a b
  have aux (u v : V i) (huv : u ≤ v) : atLabel i u P ≤ atLabel i v P := by
    intro x
    apply h
    intro j
    by_cases hj : j = i
    · subst j
      simpa
    · simp [hj]
  exact (le_total a b).imp (aux a b) (aux b a)

theorem monotone_ample [∀ i, LinearOrder (V i)] (h : Monotone P) : Ample s P :=
  nested_ample (nested_monotone h)

variable [Fintype I] [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] (w : Law V) (o : Point V)

/-- A monotone omitted family gives equality, even at zero product. -/
theorem shifted_equality [∀ i, LinearOrder (V i)] (h : Monotone P) :
    minor w o univ P = Hbox w o univ P :=
  (kernel_classification w o P).2.mpr (Or.inr (monotone_ample h))

/-- At total mass one, every face with a first label is allowed. -/
theorem shifted_first [∀ i, LinearOrder (V i)] (h : Monotone P)
    (ht : ∀ i, ∑ a, w.p i a = 1) (hp : 0 < Hbox w o univ P)
    (x : Point V) (i : I) (hi : ∀ a, x i ≤ a) : ¬ P x := by
  intro hx
  have hall (a : V i) : P (update x i a) := by
    apply h _ hx
    intro j
    by_cases hj : j = i
    · subst j
      simpa using hi a
    · simp [hj]
  let y := update x i (o i)
  have hy : y ∈ grid o (univ.erase i) := by simp [on_grid,y]
  have he : lineMass w P i y = 0 := by simp [lineMass,y,hall,ht]
  exact hp.ne' (prod_eq_zero (mem_univ i) (prod_eq_zero hy he))

end Ferrers.Restriction

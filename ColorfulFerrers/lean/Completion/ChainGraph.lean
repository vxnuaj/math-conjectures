import Completion.Neighbors

/-! Nesting is a condition on ordinary neighborhoods. Either side can
be used, and complementation reverses the inclusions. -/
open Finset Function
open scoped Classical
namespace Ferrers.Bipartite
variable {A B : Type}

def NestedRows (E : Finset (A × B)) :=
  ∀ a c, (∀ b, (a,b) ∈ E → (c,b) ∈ E) ∨ (∀ b, (c,b) ∈ E → (a,b) ∈ E)

def NestedColumns (E : Finset (A × B)) :=
  ∀ b d, (∀ a, (a,b) ∈ E → (a,d) ∈ E) ∨ (∀ a, (a,d) ∈ E → (a,b) ∈ E)

def Rectangle (E : Finset (A × B)) (a c : A) (b d : B) :=
  (a,b) ∉ E ∧ (c,b) ∈ E ∧ (c,d) ∉ E ∧ (a,d) ∈ E

theorem rows_iff (E : Finset (A × B)) :
    NestedRows E ↔ ∀ a c b d, ¬ Rectangle E a c b d := by
  constructor
  · rintro h a c b d ⟨ab,cb,cd,ad⟩
    exact (h a c).elim (fun l => cd (l d ad)) (fun r => ab (r b cb))
  intro h a c
  by_contra! hn
  obtain ⟨⟨d,ad,cd⟩,⟨b,cb,ab⟩⟩ := hn
  exact h a c b d ⟨ab,cb,cd,ad⟩

theorem columns_iff (E : Finset (A × B)) :
    NestedColumns E ↔ NestedRows E := by
  rw [rows_iff]
  constructor
  · rintro h a c b d ⟨ab,cb,cd,ad⟩
    exact (h b d).elim (fun l => cd (l c cb)) (fun r => ab (r a ad))
  intro h b d
  by_contra! hn
  obtain ⟨⟨c,cb,cd⟩,⟨a,ad,ab⟩⟩ := hn
  exact h a c b d ⟨ab,cb,cd,ad⟩

theorem squares_iff (E : Finset (A × B)) :
    Squares univ (omitted E) ↔ NestedRows E := by
  constructor
  · intro sq
    rw [rows_iff]
    rintro a c b d ⟨ab,cb,cd,ad⟩
    have h := sq false true (mem_univ _) (mem_univ _) Bool.false_ne_true a c b d (points A B (a,b))
    simp only [step,omitted,update_self,update_of_ne Bool.false_ne_true,
      update_of_ne (Ne.symm Bool.false_ne_true),Bool.false_eq_true,↓reduceIte,le_Prop_eq] at h
    tauto
  intro hn i j _ _ ne a c b d p
  cases i <;> cases j <;> try contradiction
  · have h := hn a c
    simp only [step,omitted,update_self,update_of_ne Bool.false_ne_true,
      update_of_ne (Ne.symm Bool.false_ne_true),Bool.false_eq_true,↓reduceIte,le_Prop_eq]
    rcases h with l|l <;> have u := l b <;> have v := l d <;> tauto
  have h := (columns_iff E).mpr hn a c
  simp only [step,omitted,update_self,update_of_ne Bool.false_ne_true,
    update_of_ne (Ne.symm Bool.false_ne_true),Bool.false_eq_true,↓reduceIte,le_Prop_eq]
  rcases h with l|l <;> have u := l b <;> have v := l d <;> tauto

theorem at_most_one {I : Type} [DecidableEq I] {V : I → Type} (s : Finset I)
    (h : s.card ≤ 1) (P : Rel V) : Ample s P := by
  induction s using Finset.strongInductionOn generalizing P with
  | _ s ih =>
    refine ample_iff.mpr ⟨?_,?_⟩
    · intro i j hi hj ne
      exact (ne (card_le_one.mp h i hi j hj)).elim
    intro _ i _ _ hi
    exact ih _ (erase_ssubset hi) ((card_le_card (erase_subset i s)).trans h) _

theorem ample_iff_nested (E : Finset (A × B)) :
    Ample univ (omitted E) ↔ NestedRows E := by
  refine ⟨fun h => (squares_iff E).mp h.squares,fun h => ample_iff.mpr
    ⟨(squares_iff E).mpr h,?_⟩⟩
  intro _ i _ _ _
  exact at_most_one _ (by cases i <;> decide) _

theorem nested_compl [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (E : Finset (A × B)) : NestedRows Eᶜ ↔ NestedRows E := by
  simp only [NestedRows,mem_compl,not_imp_not,or_comm]

end Ferrers.Bipartite

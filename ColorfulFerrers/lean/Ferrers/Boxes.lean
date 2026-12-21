import Mathlib.Data.Finset.Basic

namespace Ferrers
variable {I : Type} [DecidableEq I] {V : I → Type}
abbrev Rel (V : I → Type) := ((i : I) → V i) → Prop
abbrev Op (V : I → Type) := Rel V → Rel V

/-- True selects intersection, false selects union. Equal labels give a slice. -/
def step (q : Bool) (i : I) (a b : V i) (P : Rel V) : Rel V :=
  fun x => if q then P (Function.update x i a) ∧ P (Function.update x i b)
           else P (Function.update x i a) ∨ P (Function.update x i b)

/-- A block of like quantifiers, each axis used once. -/
inductive Block (V : I → Type) (q : Bool) : Finset I → Op V → Prop where
  | nil : Block V q ∅ id
  | snoc {s f} (h : Block V q s f) (i : I) (a b : V i) (hi : i ∉ s) :
      Block V q (insert i s) (fun P => f (step q i a b P))

/-- Coordinates outside the two blocks are fixed by x. -/
def Ample (s : Finset I) (P : Rel V) : Prop :=
  ∀ ⦃t u : Finset I⦄ ⦃A B : Op V⦄, Block V true t A → Block V false u B →
    t ⊆ s → u ⊆ s → Disjoint t u → A (B P) ≤ B (A P)

def Squares (s : Finset I) (P : Rel V) : Prop :=
  ∀ (i j : I), i ∈ s → j ∈ s → i ≠ j → ∀ (a b : V i) (c d : V j),
    step true i a b (step false j c d P) ≤ step false j c d (step true i a b P)

variable {s t u : Finset I} {P : Rel V} {A B : Op V} {q : Bool}

theorem Block.mono (h : Block V q t A) : Monotone A := by
  induction h with
  | nil => exact monotone_id
  | snoc h i a b hi ih =>
    intro P Q hp
    apply ih
    intro x
    cases q <;> simp only [step, Bool.false_eq_true, ↓reduceIte]
    · exact Or.imp (hp _) (hp _)
    · exact And.imp (hp _) (hp _)

theorem Block.free (h : Block V false t A) (i : I) (a b : V i) (hi : i ∉ t) (P : Rel V) :
    A (step true i a b P) ≤ step true i a b (A P) := by
  induction h generalizing P with
  | nil => exact le_rfl
  | @snoc t A h j c d hj ih =>
      simp only [Finset.mem_insert, not_or] at hi
      refine le_trans (h.mono ?_) (ih hi.2 _)
      intro x
      simp only [step, Bool.false_eq_true, ↓reduceIte,
        Function.update_comm hi.1]
      tauto


theorem Block.push (h : Block V true t A) (i : I) (a b : V i) (hi : i ∉ t) (P : Rel V) :
    step false i a b (A P) ≤ A (step false i a b P) := by
  induction h generalizing P with
  | nil => exact le_rfl
  | @snoc t A h j c d hj ih =>
    simp only [Finset.mem_insert, not_or] at hi
    refine le_trans (ih hi.2 _) (h.mono ?_)
    intro x
    simp only [step, Bool.false_eq_true, ↓reduceIte, Function.update_comm hi.1]
    tauto

theorem Ample.reduce (h : Ample s P) (q : Bool) (i : I) (a b : V i) (hi : i ∈ s) :
    Ample (s.erase i) (step q i a b P) := by
  intro t u A B ha hb ht hu hd
  have it : i ∉ t := fun m => (Finset.mem_erase.mp (ht m)).1 rfl
  have iu : i ∉ u := fun m => (Finset.mem_erase.mp (hu m)).1 rfl
  have ts := ht.trans (Finset.erase_subset i s)
  have us := hu.trans (Finset.erase_subset i s)
  cases q
  · exact le_trans (h ha (hb.snoc i a b iu) ts (Finset.insert_subset hi us)
      (by simp [it, hd])) (hb.mono (ha.push i a b it P))
  · have w : B (step true i a b P) ≤ step true i a b (B P) :=
      hb.free i a b iu P
    exact le_trans (ha.mono w) (h (ha.snoc i a b it) hb (Finset.insert_subset hi ts)
      us (by simp [iu, hd]))

theorem Ample.squares (h : Ample s P) : Squares s P := by
  intro i j hi hj ne a b c d
  exact h (.snoc .nil i a b (by simp)) (.snoc .nil j c d (by simp))
    (by simpa) (by simpa) (by simp [ne])

/-- Test by reducing one coordinate in every possible way. -/
theorem ample_iff : Ample s P ↔ Squares s P ∧
    ∀ (q : Bool) (i : I) (a b : V i), i ∈ s → Ample (s.erase i) (step q i a b P) := by
  refine ⟨fun h => ⟨h.squares, h.reduce⟩, ?_⟩
  rintro ⟨sq, red⟩ t u A B ha hb ht hu hd
  cases ha with
  | nil => exact le_rfl
  | @snoc t A ha i a b hi =>
    obtain ⟨his, ts⟩ := Finset.insert_subset_iff.mp ht
    have iu : i ∉ u := fun m => Finset.disjoint_left.mp hd (by simp) m
    have tu : Disjoint t u := hd.mono_left (Finset.subset_insert _ _)
    have move : step true i a b (B P) ≤ B (step true i a b P) := by
      cases hb with
      | nil => exact le_rfl
      | @snoc u B hb j c d hj =>
        obtain ⟨hjs, us⟩ := Finset.insert_subset_iff.mp hu
        simp only [Finset.mem_insert, not_or] at iu
        refine le_trans (red false j c d hjs (.snoc .nil i a b (by simp)) hb
          (by simp [iu.1, his]) (Finset.subset_erase.mpr ⟨us, hj⟩) (by simp [iu.2]))
          (hb.mono (sq i j his hjs iu.1 a b c d))
    exact le_trans (ha.mono move) (red true i a b his ha hb
      (Finset.subset_erase.mpr ⟨ts, hi⟩) (Finset.subset_erase.mpr ⟨hu, iu⟩) tu)
end Ferrers

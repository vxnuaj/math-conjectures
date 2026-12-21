/- Trace unit slots in a ranked graph from a source to a stop. -/
import Msverify.ExternalInputs.Planar.Embedding.Pair
import Mathlib.Logic.Relation

namespace Msverify.Planar
open Finset Color Relation
variable {S V : Type*} {s : V} {l : S → V} {o : S → ℕ} {m : S → S}

/-- A local pairing at every vertex other than the source. Fixed points of
the edge involution are stops. At other slots the two ends have opposite roles. -/
structure Wiring (l : S → V) (o : S → ℕ) (m : S → S) (s : V) where
  rank : V → ℕ
  input : S → Prop
  pair : S → S
  distinct : ∀ ⦃x y⦄, l x = l y → o x = o y → x = y
  invol : Function.Involutive m
  away : ∀ z, input z → l z ≠ s
  final : ∀ z, m z = z → l z ≠ s
  stopRight : ∀ z, m z = z → ¬input z
  opposite : ∀ z, m z ≠ z → (input (m z) ↔ ¬ input z)
  inc : ∀ z, ¬input z → m z ≠ z → rank (l z) < rank (l (m z))
  same : ∀ z, input z → l (pair z) = l z
  sends : ∀ z, input z → ¬input (pair z)
  inject : ∀ x y, input x → input y → pair x = pair y → x = y
  onto : ∀ z, ¬input z → l z ≠ s → ∃ x, input x ∧ pair x = z
  localOrder : ∀ x y, input x → input y → l x = l y →
    (Between (o x) (o (pair x)) (o y) ↔ Between (o x) (o (pair x)) (o (pair y)))
  stops : ∀ v, Block l o v (fun z => l z = v ∧ m z = z)

namespace Wiring
variable (W : Wiring l o m s)
variable {a b c : S} {w : V}

def Hop (a b : S) : Prop := W.input (m a) ∧ W.pair (m a) = b

abbrev Follows := ReflTransGen W.Hop

theorem back (ha : W.input a) : m a ≠ a := fun e => W.stopRight a e ha

theorem other (ha : W.input a) : ¬ W.input (m a) := by
  rw [W.opposite a (W.back ha)]
  exact fun hn => hn ha

theorem arrives (h : W.Hop a b) : l b = l (m a) := h.2 ▸ W.same _ h.1

theorem advances (h : W.Hop a b) : W.rank (l a) < W.rank (l b) := by
  rw [W.arrives h]
  have hn := W.other h.1
  rw [W.invol a] at hn
  exact W.inc _ hn (fun he => hn (he ▸ h.1))

theorem right (h : W.Hop a b) : ¬ W.input b := h.2 ▸ W.sends _ h.1

theorem not_source (h : W.Hop a b) : l b ≠ s :=
  (W.arrives h).symm ▸ W.away _ h.1

theorem pred (ha : ¬ W.input a) (hne : l a ≠ s) : ∃ b, W.Hop b a := by
  obtain ⟨x,hx,h⟩ := W.onto a ha hne
  refine ⟨m x,?_⟩
  unfold Hop
  rw [W.invol]
  exact ⟨hx,h⟩

theorem source_out (ha : l a = s) : ¬ W.input a := fun h => W.away a h ha

theorem walk_out (ha : l a = s) (h : W.Follows a b) : ¬ W.input b := by
  rcases h.cases_tail with e|⟨c,_,hc⟩
  · exact e.symm ▸ W.source_out ha
  exact W.right hc

theorem parent (h : W.Hop b a) (h' : W.Hop c a) : b = c :=
  W.invol.injective (W.inject _ _ h.1 h'.1 (h.2.trans h'.2.symm))

theorem start (ha : ¬W.input a) : ∃ b, l b = s ∧ W.Follows b a := by
  induction he : W.rank (l a) using Nat.strong_induction_on generalizing a with
  | h n ih =>
    by_cases h : l a = s
    · exact ⟨a,h,.refl⟩
    obtain ⟨b,hb⟩ := W.pred ha h
    have hb' := W.other hb.1
    rw [W.invol] at hb'
    obtain ⟨c,hc,hcb⟩ := ih _ ((W.advances hb).trans_eq he) hb' rfl
    exact ⟨c,hc,hcb.tail hb⟩

theorem start_unique (ha : l a = s) (hb : l b = s) (h : W.Follows a c)
    (h' : W.Follows b c) : a = b := by
  induction h with
  | refl =>
    rcases h'.cases_tail with e|⟨_,_,hc⟩
    · exact e
    exact (W.not_source hc ha).elim
  | tail _ hx ih =>
    rcases h'.cases_tail with e|⟨_,hy,hz⟩
    · exact (W.not_source hx ((congrArg l e).trans hb)).elim
    exact ih ((W.parent hx hz).symm ▸ hy)

theorem comparable (h : W.Follows a b) (h' : W.Follows a c) :
    W.Follows b c ∨ W.Follows c b := by
  induction h using ReflTransGen.head_induction_on with
  | refl => exact Or.inl h'
  | head hx hy ih =>
    rcases h'.cases_head with e|⟨_,hz,ht⟩
    · exact Or.inr (e ▸ hy.head hx)
    exact ih ((hx.2.symm.trans hz.2).symm ▸ ht)

theorem advance_or (h : W.Follows a b) :
    a = b ∨ W.rank (l a) < W.rank (l b) := by
  induction h with
  | refl => exact Or.inl rfl
  | tail _ hx ih =>
    rcases ih with rfl|h
    · exact Or.inr (W.advances hx)
    exact Or.inr (h.trans (W.advances hx))

theorem unique_at (h : W.Follows a b) (h' : W.Follows a c) (he : l b = l c) : b = c := by
  rcases W.comparable h h' with h1|h1
  · exact (W.advance_or h1).resolve_right (by rw [he]; exact lt_irrefl _)
  exact ((W.advance_or h1).resolve_right (by rw [he]; exact lt_irrefl _)).symm

theorem terminal (h : W.Follows a b) (he : m a = a) : a = b := by
  rcases h.cases_head with h1|⟨_,hc,_⟩
  · exact h1
  exact (W.stopRight a he (he ▸ hc.1)).elim

theorem finish [Fintype S] (ha : l a = s) : ∃ b, W.Follows a b ∧ m b = b := by
  classical
  obtain ⟨b,hb,hm⟩ := exists_max_image (univ.filter (W.Follows a)) (fun x => W.rank (l x))
    ⟨a,mem_filter.mpr ⟨mem_univ _,.refl⟩⟩
  have h := (mem_filter.mp hb).2
  refine ⟨b,h,?_⟩
  by_contra hn
  have hx : W.Hop b (W.pair (m b)) :=
    ⟨(W.opposite b hn).mpr (W.walk_out ha h),rfl⟩
  exact (W.advances hx).not_ge (hm _ (mem_filter.mpr ⟨mem_univ _,h.tail hx⟩))

theorem finish_unique (h : W.Follows a b) (h' : W.Follows a c)
    (hb : m b = b) (hc : m c = c) : b = c := by
  rcases W.comparable h h' with h1|h1
  · exact W.terminal h1 hb
  exact (W.terminal h1 hc).symm

abbrev Roots (l : S → V) (s : V) := {z // l z = s}

variable {j : Roots l s}

theorem owner_spec (z : S) : ∃ j : Roots l s, W.Follows j.val z ∨
    (W.input z ∧ W.Follows j.val (W.pair z)) := by
  by_cases h : W.input z
  · obtain ⟨a,ha,hb⟩ := W.start (W.sends _ h)
    exact ⟨⟨a,ha⟩,Or.inr ⟨h,hb⟩⟩
  obtain ⟨a,ha,hb⟩ := W.start h
  exact ⟨⟨a,ha⟩,Or.inl hb⟩

noncomputable def owner (z : S) := (W.owner_spec z).choose

theorem owned (h : W.Follows j.val a) : W.owner a = j := by
  rcases (W.owner_spec a).choose_spec with hr|⟨hi,_⟩
  · exact Subtype.ext (W.start_unique (W.owner a).property j.property hr h)
  exact (W.walk_out j.property h hi).elim

theorem owned_in (ha : W.input a) (h : W.Follows j.val (W.pair a)) : W.owner a = j := by
  rcases (W.owner_spec a).choose_spec with hr|⟨_,hr⟩
  · exact (W.walk_out (W.owner a).property hr ha).elim
  exact Subtype.ext (W.start_unique (W.owner a).property j.property hr h)

theorem tracked (ha : ¬W.input a) : W.Follows (W.owner a).val a :=
  (W.owner_spec a).choose_spec.resolve_right (fun h => ha h.1)

def Visit (w : V) (j : Roots l s) := ∃ z, W.Follows j.val z ∧ l z = w

theorem dep_exists (w : V) (j : Roots l s) : ∃ z, W.Visit w j → W.Follows j.val z ∧ l z = w := by
  by_cases h : W.Visit w j
  · exact ⟨_,fun _ => h.choose_spec⟩
  exact ⟨j.val,fun hv => (h hv).elim⟩

noncomputable def dep (w : V) (j : Roots l s) := (W.dep_exists w j).choose

theorem depart (h : W.Visit w j) : W.Follows j.val (W.dep w j) ∧ l (W.dep w j) = w :=
  (W.dep_exists _ _).choose_spec h

theorem at_dep (h : W.Follows j.val a) (he : l a = w) : W.dep w j = a :=
  W.unique_at (W.depart ⟨a,h,he⟩).1 h ((W.depart ⟨a,h,he⟩).2.trans he.symm)

theorem arr_exists (z : S) : ∃ x, ¬W.input z → l z ≠ s → W.input x ∧ W.pair x = z := by
  by_cases h : ¬W.input z ∧ l z ≠ s
  · exact ⟨_,fun _ _ => (W.onto z h.1 h.2).choose_spec⟩
  exact ⟨z,fun h1 h2 => (h ⟨h1,h2⟩).elim⟩

noncomputable def arr (w : V) (j : Roots l s) := (W.arr_exists (W.dep w j)).choose

theorem arrival (h : W.Visit w j) (hn : w ≠ s) :
    W.input (W.arr w j) ∧ W.pair (W.arr w j) = W.dep w j :=
  (W.arr_exists _).choose_spec (W.walk_out j.property (W.depart h).1)
    (fun e => hn ((W.depart h).2.symm.trans e))

theorem arrived (h : W.Visit w j) (hn : w ≠ s) :
    l (W.arr w j) = w ∧ W.owner (W.arr w j) = j := by
  obtain ⟨hi,hp⟩ := W.arrival h hn
  rw [← W.same _ hi,hp]
  exact ⟨(W.depart h).2,W.owned_in hi (by rw [hp]; exact (W.depart h).1)⟩


end Wiring
end Msverify.Planar


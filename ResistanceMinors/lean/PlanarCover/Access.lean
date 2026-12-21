module
public import PlanarCover.Charges
/-! Coloured access along strictly descending paths. -/
@[expose] public section
noncomputable section
namespace Cover.Voltage.Slabs
open Finset Five
variable {V : Type} [DecidableEq V] {G : V → Finset V}
variable {A B X : Finset V} {f : V → ℚ} {x y u v : V}
variable {c d : V → Fin 3} {a : Fin 3} {k : ℕ}

inductive Access (G : V → Finset V) (A : Finset V) (f : V → ℚ) (a : Fin 3) (c : V → Fin 3) :
    V → Prop
  | base {x : V} : x ∈ A → Access G A f a c x
  | move {x y : V} : Access G A f a c x → x ∈ A ∨ c x = a → 0 < flow G f x y → Access G A f a c y

lemma Access.copy (h : Access G A f a c x) (s : ∀ u, f x < f u → c u = d u) :
    Access G A f a d x := by
  induction h with
  | base i => exact .base i
  | @move x y _ p e ih =>
    have g := (flow_pos.mp e).2
    exact .move (ih (fun u i => s u (g.trans i))) (by rwa [← s x g]) e

lemma access_iff (s : ∀ z, z ≠ u → c z = d z) (p : f u ≤ f x) :
    Access G A f a c x ↔ Access G A f a d x := by
  have l (z) (e : f x < f z) : c z = d z := s z (fun b => (lt_of_le_of_lt p e).ne (congrArg f b.symm))
  exact ⟨fun h => h.copy l,fun h => h.copy (fun z e => (l z e).symm)⟩

def coloured (G : V → Finset V) (X A B : Finset V) (f : V → ℚ) (a : Fin 3) (c : V → Fin 3) : Finset V := by
  classical
  exact A ∪ (interior X A B).filter fun x => Access G A f a c x ∧ c x = a

lemma mem_coloured : x ∈ coloured G X A B f a c ↔
    x ∈ A ∨ x ∈ interior X A B ∧ Access G A f a c x ∧ c x = a := by
  classical
  simp [coloured]

lemma in_pole (h : Solved G X A B f) (e : 0 < flow G f x y)
    (i : Access G A f a c x) (j : x ∈ A ∨ c x = a) : x ∈ coloured G X A B f a c := by
  obtain ⟨l,r,_⟩ := flow_end h e
  exact mem_coloured.mpr (or_iff_not_imp_left.mpr fun n => ⟨inside.mpr ⟨l,n,r⟩,i,j.resolve_left n⟩)

lemma pole_edge (h : Solved G X A B f) (i : Access G A f a c x) (n : x ∉ A) :
    adj G (coloured G X A B f a c) x := by
  cases i with
  | base j => exact False.elim (n j)
  | move z j e => exact ⟨_,in_pole h e z j,(flow_pos.mp e).1⟩

lemma pole_connected (h : Solved G X A B f) (a : Fin 3) (c : V → Fin 3) :
    conn G (coloured G X A B f a c) := by
  let P := coloured G X A B f a c
  intro b e
  have l : A ⊆ P := fun _ z => mem_coloured.mpr (.inl z)
  obtain ⟨z,hz⟩ := h.na
  have t (x) (j : x ∈ A) := h.ca b (fun _ _ i w g => e _ _ (l i) (l w) g) x z j hz
  have reach (x) (i : Access G A f a c x) (p : x ∈ P) : b x = b z := by
    induction i with
    | base j => exact t _ j
    | move r j g ih =>
      have m := in_pole h g r j
      exact (e _ _ m p (flow_pos.mp g).1).symm.trans (ih m)
  have equal (x) (p : x ∈ P) : b x = b z := by
    rcases mem_coloured.mp p with j|j
    · exact t x j
    exact reach x j.2.1 p
  exact fun x y u v => (equal x u).trans (equal y v).symm

def meeting (G : V → Finset V) (X A B : Finset V) (f : V → ℚ) (c : V → Fin 3) : Finset V := by
  classical
  exact (interior X A B).filter fun x => Access G A f 0 c x ∧ Access G B (flipV f) 1 c x

lemma met : x ∈ meeting G X A B f c ↔ x ∈ interior X A B ∧
    Access G A f 0 c x ∧ Access G B (flipV f) 1 c x := by
  classical
  simp [meeting]

lemma meeting_iff (s : ∀ z, z ≠ x → c z = d z) :
    x ∈ meeting G X A B f c ↔ x ∈ meeting G X A B f d := by
  rw [met,met,access_iff s le_rfl,access_iff (f := flipV f) s le_rfl]

lemma white_count (h : Solved G X A B f) (th : Thin G k) (c : V → Fin 3) :
    ((meeting G X A B f c).filter (fun x => c x = 2)).card ≤ k := by
  refine th _ _ _ (pole_connected h 0 c) (pole_connected h.dual 1 c) ?_ ?_
  · apply disjoint_left.mpr
    intro x a b
    simp only [mem_coloured,inside] at a b
    have n : x ∈ A → x ∉ B := fun e => disjoint_left.mp h.disj e
    grind
  intro x m
  obtain ⟨z,w⟩ := mem_filter.mp m
  obtain ⟨i,t,u⟩ := met.mp z
  obtain ⟨_,nx,ny⟩ := inside.mp i
  refine ⟨?_,?_,pole_edge h t nx,pole_edge h.dual u ny⟩ <;> simp [mem_coloured,nx,ny,w]

def eligible (G : V → Finset V) (A : Finset V) (f : V → ℚ) (a : Fin 3) (c : V → Fin 3)
    (u v : V) := 0 < flow G f u v ∧ Access G A f a c u ∧
      ∀ x, x ≠ u → f u ≤ f x → 0 < flow G f x v → Access G A f a c x → c x ≠ a

lemma eligible_copy (s : ∀ z, z ≠ u → c z = d z) (h : eligible G A f a c u v) :
    eligible G A f a d u v := by
  refine ⟨h.1,(access_iff s le_rfl).mp h.2.1,fun x n p e j => ?_⟩
  rw [← s x n]
  exact h.2.2 x n p e ((access_iff s p).mpr j)

lemma eligible_iff (s : ∀ z, z ≠ u → c z = d z) :
    eligible G A f a c u v ↔ eligible G A f a d u v :=
  ⟨eligible_copy s,eligible_copy (fun _ i => (s _ i).symm)⟩

lemma unique_success (j : eligible G A f a c u v ∧ c u = a)
    (l : eligible G A f a c x v ∧ c x = a) : x = u := by
  by_contra n
  rcases le_total (f u) (f x) with p|p
  · exact j.1.2.2 x n p l.1.1 l.1.2.1 l.2
  exact l.1.2.2 u (Ne.symm n) p j.1.1 j.1.2.1 j.2

lemma failed (e : 0 < flow G f u v) (i : Access G A f a c u) (n : ¬Access G A f a c v) :
    eligible G A f a c u v ∧ c u ≠ a :=
  ⟨⟨e,i,fun _ _ _ g j t => n (.move j (.inr t) g)⟩,fun j => n (.move i (.inr j) e)⟩

end Cover.Voltage.Slabs
end


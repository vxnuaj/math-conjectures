/- Companion arrows in the complement of a large point.
   A directed edge points from the light slot to a heavy slot. -/
import Msverify.K3.Independent.ForwardTypes

namespace Msverify.K3.RankArrows

open Finset

variable {ι : Type*} {D b : ℕ} {R R' : ι → ι → Prop} {S W : Finset ι}
  {x y z : ι}

def Adj (R : ι → ι → Prop) (x y : ι) : Prop := R x y ∨ R y x

theorem Adj.symm (h : Adj R x y) : Adj R y x := Or.symm h

def Shut (R : ι → ι → Prop) (P : ι → Prop) : Prop :=
  ∀ ⦃x y⦄, P x → R x y → P y

/-- On S, the complement of adjacency is transitive, by pair.
Every vertex has at least b neighbours. Two disjoint nonempty
out-closed sets in S both consist only of sinks, by intersect. -/
structure Good (D b : ℕ) (S : Finset ι) (R : ι → ι → Prop) : Prop where
  ends : ∀ ⦃x y⦄, R x y → x ∈ S ∧ y ∈ S ∧ x ≠ y
  large : D + b ≤ S.card
  pair : ∀ ⦃x y z⦄, R x y → z ∈ S → Adj R z x ∨ Adj R z y
  degree : ∀ ⦃x⦄, x ∈ S → ∃ T : Finset ι, b ≤ T.card ∧ ∀ y ∈ T, Adj R x y
  lights : ∃ T : Finset ι, D ≤ T.card ∧ ∀ x ∈ T, ∃ y, R x y
  intersect : ∀ (P Q : ι → Prop), Shut R P → Shut R Q →
    (∀ x, P x → Q x → False) → ∀ ⦃x y z⦄, P x → R x y → z ∈ S → Q z → False

theorem Good.incident (h : Good D b S R) (e : Adj R x y) : x ∈ S ∧ y ∈ S ∧ x ≠ y := by
  rcases e with e|e
  · exact h.ends e
  obtain ⟨hy,hx,ne⟩ := h.ends e
  exact ⟨hx,hy,ne.symm⟩

theorem Good.hit (h : Good D b S R) (e : Adj R x y) (hz : z ∈ S) :
    Adj R z x ∨ Adj R z y := by
  rcases e with e|e
  · exact h.pair e hz
  exact (h.pair e hz).symm

theorem Good.light_of_closed (h : Good D b S R) {P : ι → Prop}
    (sh : Shut R P) (hx : P x) (e : R x y) (hz : z ∈ S) (out : ¬P z) :
    ∃ w, R z w := by
  by_contra no
  exact h.intersect P (· = z) sh
    (fun _ _ t f => (no ⟨_,t ▸ f⟩).elim)
    (fun _ hi t => out (t ▸ hi)) hx e hz rfl

/-- The supplied relation includes a good directed subgraph. -/
def Wins (D b : ℕ) (W : Finset ι) (R : ι → ι → Prop) : Prop :=
  ∃ S : Finset ι, S ⊆ W ∧ ∃ r : ι → ι → Prop, Good D b S r ∧ ∀ ⦃x y⦄, r x y → R x y

theorem Wins.mono (h : Wins D b W R)
    (extend : ∀ x ∈ W, ∀ y ∈ W, x ≠ y → R x y → R' x y) :
    Wins D b W R' := by
  obtain ⟨_,sub,_,g,inc⟩ := h
  exact ⟨_,sub,_,g,fun _ _ e => extend _ (sub (g.ends e).1)
    _ (sub (g.ends e).2.1) (g.ends e).2.2 (inc e)⟩

variable [DecidableEq ι] {J A : Finset ι}

theorem Wins.hit (h : Wins D b W R) (sm : (W \ A).card < D) :
    ∃ x ∈ A, ∃ y ∈ W, x ≠ y ∧ R x y := by
  obtain ⟨_,sub,_,g,inc⟩ := h
  obtain ⟨T,dt,ht⟩ := g.lights
  by_contra no
  refine (not_le.mpr sm) (dt.trans (card_le_card ?_))
  intro x hx
  obtain ⟨y,e⟩ := ht _ hx
  obtain ⟨xs,ys,ne⟩ := g.ends e
  exact mem_sdiff.mpr ⟨sub xs,fun xa => no ⟨x,xa,y,sub ys,ne,inc e⟩⟩

/-- In pulling a companion pair back across J, preserve occupancy beyond
J. Require at least one of the pair in a middle event. Require both
to be in J only when their combined weight D+b is permitted. -/
def Step (D b : ℕ) (J : Finset ι) (R : ι → ι → Prop) (x y : ι) : Prop :=
  x ≠ y ∧ (D < J.card → x ∈ J ∨ y ∈ J) ∧ (x ∈ J → y ∈ J → b ≤ J.card) ∧
  ∃ i j, R i j ∧ Forward.Exchange J x i ∧ Forward.Exchange J y j

theorem Step.ends (h : Good D b S R) (e : Step D b J R x y) :
    x ∈ S ∪ J ∧ y ∈ S ∪ J ∧ x ≠ y := by
  obtain ⟨ne,_,_,_,_,a,m,n⟩ := e
  refine ⟨mem_union.mpr ?_,mem_union.mpr ?_,ne⟩
  · rcases m with rfl|m
    · exact Or.inl (h.ends a).1
    exact Or.inr m.1
  rcases n with rfl|n
  · exact Or.inl (h.ends a).2.1
  exact Or.inr n.1

omit [DecidableEq ι] in
section
theorem Step.out (hs : J.card ≤ D) (hx : x ∉ J) (hy : y ∉ J) :
    Step D b J R x y ↔ R x y ∧ x ≠ y := by
  constructor
  · rintro ⟨ne,_,_,i,j,e,m,n⟩
    rw [m.resolve_right (hx ∘ And.left),n.resolve_right (hy ∘ And.left)]
    exact ⟨e,by rwa [← m.resolve_right (hx ∘ And.left),← n.resolve_right (hy ∘ And.left)]⟩
  rintro ⟨a,ne⟩
  exact ⟨ne,fun ht => (not_lt.mpr hs ht).elim,fun h => (hx h).elim,
    _,_,a,Or.inl rfl,Or.inl rfl⟩

theorem Step.from (hx : x ∈ J) (hy : y ∉ J) :
    Step D b J R x y ↔ ∃ i ∈ J, R i y := by
  constructor
  · rintro ⟨_,_,_,i,j,e,m,n⟩
    exact ⟨i,m.elim (fun t => t ▸ hx) And.right,by rwa [n.resolve_right (hy ∘ And.left)]⟩
  rintro ⟨i,hi,e⟩
  exact ⟨fun t => hy (t ▸ hx),fun _ => Or.inl hx,fun _ h => (hy h).elim,
    _,_,e,Or.inr ⟨hx,hi⟩,Or.inl rfl⟩

theorem Step.into (hx : x ∉ J) (hy : y ∈ J) :
    Step D b J R x y ↔ ∃ i ∈ J, R x i := by
  constructor
  · rintro ⟨_,_,_,i,j,e,m,n⟩
    exact ⟨j,n.elim (fun t => t ▸ hy) And.right,by rwa [m.resolve_right (hx ∘ And.left)]⟩
  rintro ⟨i,hi,e⟩
  exact ⟨fun t => hx (t.symm ▸ hy),fun _ => Or.inr hy,fun h => (hx h).elim,
    _,_,e,Or.inl rfl,Or.inr ⟨hy,hi⟩⟩

theorem Step.inside (hx : x ∈ J) (hy : y ∈ J) :
    Step D b J R x y ↔ x ≠ y ∧ b ≤ J.card ∧ ∃ i ∈ J, ∃ j ∈ J, R i j := by
  constructor
  · rintro ⟨ne,_,hb,i,j,e,m,n⟩
    exact ⟨ne,hb hx hy,i,m.elim (fun t => t ▸ hx) And.right,j,n.elim (fun t => t ▸ hy) And.right,e⟩
  rintro ⟨ne,hb,i,hi,j,hj,e⟩
  exact ⟨ne,fun _ => Or.inl hx,fun _ _ => hb,_,_,e,Or.inr ⟨hx,hi⟩,Or.inr ⟨hy,hj⟩⟩

theorem Step.across (hx : x ∈ J) (hy : y ∉ J) :
    Adj (Step D b J R) x y ↔ ∃ i ∈ J, Adj R i y := by
  unfold Adj
  rw [Step.from hx hy,Step.into hy hx]
  grind

theorem Step.other (hx : x ∉ J) (hy : y ∉ J) (hs : J.card ≤ D) (h : Good D b S R) :
    Adj (Step D b J R) x y ↔ Adj R x y := by
  unfold Adj
  rw [Step.out hs hx hy,Step.out hs hy hx]
  exact ⟨fun e => e.imp And.left And.left,fun e =>
    e.imp (fun a => ⟨a,(h.ends a).2.2⟩) (fun a => ⟨a,(h.ends a).2.2⟩)⟩

end
end Msverify.K3.RankArrows

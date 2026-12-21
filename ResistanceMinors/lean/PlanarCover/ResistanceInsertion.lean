module
public import PlanarCover.ResistanceFacts
/-! A single triangle is an isometric extension of the old graph.
The inductive predicate below records both descendants of a decoration,
so its reduction formula concerns actual unweighted graphs. -/
@[expose] public section
namespace Cover.Voltage.Strip
open Finset Five
variable {V : Type} [DecidableEq V] {d e g : Net V}
  {x y w : V} {L : List (V × V)} {k : ℕ}

structure Insert (d e : Net V) (x y w : V) : Prop where
  edge : y ∈ d.G x
  fresh : w ∉ d.live
  graph : e.G = plus d.G x y w
  vertices : e.live = insert w d.live

lemma Insert.both (h : Insert d e x y w) : x ∈ d.live ∧ y ∈ d.live :=
  ⟨d.present _ _ h.edge,d.present _ _ ((d.sym _ _).mp h.edge)⟩

lemma Insert.ear (h : Insert d e x y w) : Ear d.G e.G x y w := by
  have iso : ∀ u, w ∉ d.G u := fun u i => h.fresh (d.present _ _ ((d.sym _ _).mp i))
  have ne : x ≠ y := by rintro rfl; exact d.simple _ h.edge
  have wx : w ≠ x := by rintro rfl; exact h.fresh h.both.1
  have wy : w ≠ y := by rintro rfl; exact h.fresh h.both.2
  refine ⟨d.sym,h.edge,ne,iso,?_⟩
  rw [h.graph]
  intro u v
  by_cases z : u = w
  · subst u
    have m : v ∉ d.G w := fun i => h.fresh (d.present _ _ i)
    simp [plus,m,wx,wy]
  unfold plus
  rw [if_neg z]
  split
  · rw [mem_insert]; tauto
  · tauto

variable [Fintype V]

lemma ball_map {W : Type} [Fintype W] [DecidableEq W]
    {G : V → Finset V} {D : W → Finset W} (p : V → W)
    (e : ∀ a b, b ∈ G a → p a = p b ∨ p b ∈ D (p a))
    {a b : V} {m : ℕ} (i : a ∈ ball G b m) : p a ∈ ball D (p b) m := by
  classical
  induction m generalizing a with
  | zero => rw [zero_ball i]; exact center ..
  | succ m ih =>
    rw [ball.eq_2] at i
    rcases mem_union.mp i with q|q
    · exact larger _ _ _ (ih q)
    obtain ⟨z,t,r⟩ := (mem_filter.mp q).2
    rcases e _ _ r with j|j
    · rw [← j]; exact larger _ _ _ (ih t)
    exact absorb _ _ (ih t) j

def SameBalls (d e : Net V) : Prop :=
  ∀ u ∈ d.live, ∀ v ∈ d.live, ∀ j, u ∈ ball d.G v j ↔ u ∈ ball e.G v j

theorem Insert.isometry (h : Insert d e x y w) : SameBalls d e := by
  let p := fun z => if z = w then x else z
  have old (z) (i : z ∈ d.live) : p z = z := if_neg (by rintro rfl; exact h.fresh i)
  have ax := old x h.both.1
  have ay := old y h.both.2
  have aw : p w = x := if_pos rfl
  have t (a b) (i : b ∈ e.G a) : p a = p b ∨ p b ∈ d.G (p a) := by
    rcases (h.ear.mem _ _).mp i with q|⟨rfl,rfl|rfl⟩|⟨rfl,rfl|rfl⟩
    · rw [old a (d.present _ _ q),old b (d.present _ _ ((d.sym _ _).mp q))]
      exact .inr q
    · exact .inl (aw.trans ax.symm)
    · rw [aw,ay]; exact .inr h.edge
    · exact .inl (ax.trans aw.symm)
    · rw [ay,aw]; exact .inr ((d.sym _ _).mp h.edge)
  intro u hu v hv j
  constructor
  · exact ball_map (D := e.G) id (fun _ _ i => .inr (h.ear.old i))
  intro i
  simpa only [old _ hu,old _ hv] using ball_map p t i

lemma SameBalls.distance (h : SameBalls d e) {a b : V} (i : a ∈ d.live) (j : b ∈ d.live) :
    Voltage.distance d.G a b = Voltage.distance e.G a b := by
  classical
  unfold Voltage.distance
  have eq := h a i b j
  split_ifs with s t t
  · exact le_antisymm (Nat.find_min' s ((eq _).mpr (Nat.find_spec t)))
      (Nat.find_min' t ((eq _).mp (Nat.find_spec s)))
  · exact (t ⟨_,(eq _).mp (Nat.find_spec s)⟩).elim
  · exact (s ⟨_,(eq _).mpr (Nat.find_spec t)⟩).elim
  · rfl

inductive Decorated : ℕ → Net V → Net V → V → V → Prop
  | base {d : Net V} {x y : V} (edge : y ∈ d.G x) : Decorated 0 d d x y
  | next {d e f g : Net V} {x y w : V} {r : ℕ} (h : Insert d e x y w)
      (left : Decorated r e f x w) (right : Decorated r f g y w) :
      Decorated (r+1) d g x y

lemma Decorated.preserve {r : ℕ} (h : Decorated r d e x y) :
    d.live ⊆ e.live ∧ SameBalls d e := by
  induction h with
  | base => exact ⟨Subset.rfl,fun _ _ _ _ _ => Iff.rfl⟩
  | @next d e f g x y w r j _ _ l z =>
    have sub : d.live ⊆ e.live := by rw [j.vertices]; exact subset_insert ..
    refine ⟨sub.trans (l.1.trans z.1),?_⟩
    intro a i b v t
    exact (j.isometry a i b v t).trans
      ((l.2 a (sub i) b (sub v) t).trans (z.2 a (l.1 (sub i)) b (l.1 (sub v)) t))

theorem realize (hk : 2 ≤ k) (r : ℕ) (s : Safe d.G ((x,y)::L) k)
    (space : d.live.card + tips r ≤ Fintype.card V) :
    ∃ e : Net V, Ext d e (tips r) ∧ Safe e.G L k ∧
      (Raised k d ((x,y)::L) → Raised k e L) ∧ Decorated r d e x y := by
  induction r generalizing d x y L with
  | zero =>
    exact ⟨d,⟨Subset.rfl,rfl,fun _ _ => rfl⟩,s.tail,fun h => h.discard,
      .base (s.edges _ List.mem_cons_self)⟩
  | succ r ih =>
    rw [tips] at space
    obtain ⟨w,nw⟩ := room (show d.live.card < Fintype.card V by omega)
    have h : y ∈ d.G x := s.edges _ List.mem_cons_self
    obtain ⟨e,a,b,t,_⟩ := extend_net s nw (d.level x) (by omega) (by omega)
      (d.lip _ _ ((d.sym _ _).mp h)) (d.lip _ _ h)
    have eq : e.live = insert w d.live :=
      (eq_of_subset_of_card_le (insert_subset t b.sub)
        (by rw [card_insert_of_notMem nw,b.count])).symm
    have j : Insert d e x y w := ⟨h,nw,a,eq⟩
    obtain ⟨g,c,u,m,i⟩ := ih (s.reserve j.ear hk) (by rw [b.count]; omega)
    obtain ⟨fnet,z,v,n,l⟩ := ih u (by rw [c.count,b.count]; omega)
    exact ⟨fnet,(b.trans c).trans z,v,fun p => n (m (p.grow nw a eq)),.next j i l⟩

end Cover.Voltage.Strip

module
public import PlanarCover.Ear
/-! Finite graph construction with distance labels and exact energy increments. -/
@[expose] public section
namespace Cover.Voltage.Strip
open Finset Five
variable {V : Type} [DecidableEq V]

structure Net (V : Type) where
  live : Finset V
  G : V → Finset V
  level : V → ℕ
  simple : ∀ x, x ∉ G x
  sym : Sym G
  present : ∀ u v, v ∈ G u → u ∈ live
  lip : ∀ u v, v ∈ G u → level u ≤ level v + 1
  connected : conn G live

variable {k : ℕ} {d e g : Net V} {m n : ℕ} {x y w : V} {L : List (V × V)}

/-- Adds exactly n vertices and preserves old distance labels. -/
structure Ext (d e : Net V) (n : ℕ) : Prop where
  sub : d.live ⊆ e.live
  count : e.live.card = d.live.card + n
  fix : ∀ v ∈ d.live, e.level v = d.level v

omit [DecidableEq V] in
lemma Ext.trans (a : Ext d e m) (b : Ext e g n) : Ext d g (m+n) :=
  ⟨a.sub.trans b.sub,by rw [b.count,a.count,add_assoc],
    fun u hu => (b.fix _ (a.sub hu)).trans (a.fix _ hu)⟩

lemma endpoints (s : Safe d.G ((x,y)::L) k) : x ∈ d.live ∧ y ∈ d.live := by
  have h : y ∈ d.G x := s.edges _ List.mem_cons_self
  exact ⟨d.present _ _ h,d.present _ _ ((d.sym _ _).mp h)⟩

def plus (G : V → Finset V) (x y w u : V) :=
  if u = w then ({x,y} : Finset V)
  else if u = x ∨ u = y then insert w (G u) else G u

lemma new_ear (s : Safe d.G ((x,y)::L) k) (nw : w ∉ d.live) :
    Ear d.G (plus d.G x y w) x y w := by
  have edge : y ∈ d.G x := s.edges _ List.mem_cons_self
  have iso : ∀ v, w ∉ d.G v := fun v ev => nw (d.present _ _ ((d.sym _ _).mp ev))
  have ne : x ≠ y := by rintro rfl; exact d.simple _ edge
  have wx : w ≠ x := by rintro rfl; exact nw (d.present _ _ edge)
  have wy : w ≠ y := by rintro rfl; exact iso _ edge
  refine ⟨d.sym,edge,ne,iso,?_⟩
  intro u v
  by_cases a : u = w
  · subst u
    simp [plus,wx,wy,show v ∉ d.G w from fun h => nw (d.present _ _ h)]
  unfold plus
  rw [if_neg a]
  split
  · rw [mem_insert]; tauto
  · tauto

lemma extend_net (s : Safe d.G ((x,y)::L) k) (nw : w ∉ d.live)
    (j : ℕ) (h1 : d.level x ≤ j+1) (h2 : j ≤ d.level x+1)
    (h3 : d.level y ≤ j+1) (h4 : j ≤ d.level y+1) :
    ∃ e : Net V, e.G = plus d.G x y w ∧ Ext d e 1 ∧ w ∈ e.live ∧ e.level w = j := by
  have h := new_ear s nw
  let D := plus d.G x y w
  let l (v) := if v = w then j else d.level v
  have l0 (v) (hv : v ∈ d.live) : l v = d.level v :=
    if_neg (by rintro rfl; contradiction)
  have lx := l0 _ (endpoints s).1
  have ly := l0 _ (endpoints s).2
  have lw : l w = j := by simp [l]
  have simple (u) : u ∉ D u := by
    intro e
    rcases (h.mem _ _).mp e with e|e|e
    · exact d.simple _ e
    · exact e.2.elim (fun f => h.xw (f.symm.trans e.1)) (fun f => h.yw (f.symm.trans e.1))
    · exact e.2.elim (fun f => h.xw (f.symm.trans e.1)) (fun f => h.yw (f.symm.trans e.1))
  have pres (u v) (ev : v ∈ D u) : u ∈ insert w d.live := by
    rcases (h.mem _ _).mp ev with k|⟨rfl,_⟩|⟨_,k|k⟩
    · exact mem_insert_of_mem (d.present _ _ k)
    · exact mem_insert_self ..
    · rw [k]; exact mem_insert_of_mem (endpoints s).1
    · rw [k]; exact mem_insert_of_mem (endpoints s).2
  have lip (u v) (ev : v ∈ D u) : l u ≤ l v+1 := by
    rcases (h.mem _ _).mp ev with k|⟨a,b|b⟩|⟨a,b|b⟩
    · rw [l0 _ (d.present _ _ k),l0 _ (d.present _ _ ((d.sym _ _).mp k))]
      exact d.lip _ _ k
    · rwa [a,b,lw,lx]
    · rwa [a,b,lw,ly]
    · rwa [a,b,lw,lx]
    · rwa [a,b,lw,ly]
  have co : conn D d.live := fun c eq => d.connected c
    (fun u v hu hv ev => eq u v hu hv (h.old ev))
  have co' : conn D (insert w d.live) := by
    have t : adj D d.live w := ⟨x,(endpoints s).1,(h.mem _ _).mpr (.inr (.inr ⟨rfl,.inl rfl⟩))⟩
    simpa using grow D d.live {w} co (by simpa using t)
  exact ⟨⟨insert w d.live,D,l,simple,h.dsym,pres,lip,co'⟩,rfl,
    ⟨subset_insert ..,card_insert_of_notMem nw,l0⟩,mem_insert_self ..,lw⟩


variable [Fintype V]
lemma growth (s : Safe d.G ((x,y)::L) k) (nw : w ∉ d.live) (f : V → ℚ) :
    E (plus d.G x y w) f = E d.G f + 2*(f x-f w)^2 + 2*(f y-f w)^2 := by
  have h := new_ear s nw
  have empty : d.G w = ∅ := eq_empty_iff_forall_notMem.mpr fun v e => nw (d.present _ _ e)
  have step (u : V) :
      (∑ v ∈ plus d.G x y w u, (f u-f v)^2) =
        (∑ v ∈ d.G u, (f u-f v)^2) +
        (if u = x then (f x-f w)^2 else 0) +
        (if u = y then (f y-f w)^2 else 0) +
        (if u = w then (f x-f w)^2 + (f y-f w)^2 else 0) := by
    by_cases uw : u = w
    · subst u
      simp [plus,empty,h.distinct,Ne.symm h.xw,Ne.symm h.yw]
      ring
    by_cases ux : u = x
    · subst u
      simp [plus,uw,h.distinct,sum_insert (h.iso _),add_comm]
    by_cases uy : u = y
    · subst u
      simp [plus,uw,ux,sum_insert (h.iso _),add_comm]
    simp [plus,uw,ux,uy]
  unfold E
  simp only [step,sum_add_distrib]
  simp
  ring

omit [DecidableEq V] in
lemma room {S : Finset V} (le : S.card < Fintype.card V) : ∃ w, w ∉ S := by
  by_contra! h
  have eq : S = univ := eq_univ_iff_forall.mpr h
  simp [eq] at le

theorem add_reserved (hk : 2 ≤ k) (s : Safe d.G ((x,y)::L) k) (le : d.live.card < Fintype.card V)
    (j : ℕ) (h1 : d.level x ≤ j+1) (h2 : j ≤ d.level x+1)
    (h3 : d.level y ≤ j+1) (h4 : j ≤ d.level y+1) :
    ∃ (e : Net V) (w : V), Ext d e 1 ∧ w ∈ e.live ∧ e.level w = j ∧
      Safe e.G ((x,w)::(y,w)::L) k ∧
      ∀ f : V → ℚ, E e.G f = E d.G f + 2*(f x-f w)^2 + 2*(f y-f w)^2 := by
  obtain ⟨w,nw⟩ := room le
  obtain ⟨e,eq,t,a,b⟩ := extend_net s nw j h1 h2 h3 h4
  exact ⟨e,w,t,a,b,eq ▸ s.reserve (new_ear s nw) hk,by rw [eq]; exact growth s nw⟩

theorem add_tip (s : Safe d.G ((x,y)::L)) (le : d.live.card < Fintype.card V)
    (j : ℕ) (h1 : d.level x ≤ j+1) (h2 : j ≤ d.level x+1)
    (h3 : d.level y ≤ j+1) (h4 : j ≤ d.level y+1) :
    ∃ (e : Net V) (w : V), Ext d e 1 ∧ w ∈ e.live ∧ e.level w = j ∧
      Safe e.G ((x,w)::(y,w)::L) ∧
      ∀ f : V → ℚ, E e.G f = E d.G f + 2*(f x-f w)^2 + 2*(f y-f w)^2 :=
  add_reserved le_rfl s le j h1 h2 h3 h4

lemma full (s : Safe d.G L k) (h : d.live.card = Fintype.card V) :
    SimpleConnected d.G ∧ Excludes d.G (k+1) := by
  have all : d.live = univ := eq_univ_of_card d.live h
  have c := d.connected
  rw [all] at c
  exact ⟨⟨d.simple,d.sym,fun z eq => fun u v _ _ =>
    c z (fun i j _ _ => eq i j trivial trivial) u v (mem_univ _) (mem_univ _)⟩,
    excludes_of_thin d.sym s.thin⟩

lemma distant (b a : V) (j : ℕ) (ha : a ∈ ball d.G b j) :
    d.level b ≤ d.level a + j := by
  classical
  induction j generalizing a with
  | zero =>
    simp [ball] at ha
    simp [ha]
  | succ j ih =>
    rw [ball] at ha
    rcases mem_union.mp ha with m|m
    · have := ih a m
      omega
    obtain ⟨_,x,hx,e⟩ := mem_filter.mp m
    have := ih x hx
    have := d.lip _ _ e
    omega

end Cover.Voltage.Strip

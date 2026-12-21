module
public import PlanarCover.Criterion
/-! Adding one triangle to an available edge of a partial triangulation. -/
@[expose] public section
namespace Cover.Voltage.Strip
open Finset Five
variable {V : Type} [DecidableEq V] {G D : V → Finset V} {A B T : Finset V} {x y w u v : V}

/-- A new vertex attached just to x and y, keeping every old edge. -/
structure Ear (G D : V → Finset V) (x y w : V) : Prop where
  sym : Sym G
  edge : y ∈ G x
  distinct : x ≠ y
  iso : ∀ z, w ∉ G z
  mem : ∀ a b, b ∈ D a ↔ b ∈ G a ∨
    a = w ∧ (b = x ∨ b = y) ∨ b = w ∧ (a = x ∨ a = y)

namespace Ear
variable (h : Ear G D x y w)
include h

omit [DecidableEq V] in
lemma xw : x ≠ w := by
  rintro rfl
  exact h.iso _ ((h.sym _ _).mp h.edge)

omit [DecidableEq V] in
lemma yw : y ≠ w := by
  rintro rfl
  exact h.iso _ h.edge

lemma dsym : Sym D := by
  intro a b
  rw [h.mem,h.mem,h.sym a b]
  tauto

omit [DecidableEq V] in
lemma old (e : v ∈ G u) : v ∈ D u := (h.mem _ _).mpr (.inl e)

omit [DecidableEq V] in
lemma tip (e : v ∈ D w) : v = x ∨ v = y := by
  rcases (h.mem _ _).mp e with a|a|a
  · exact (h.iso _ ((h.sym _ _).mp a)).elim
  · exact a.2
  · exact (a.2.elim (Ne.symm h.xw) (Ne.symm h.yw)).elim

omit [DecidableEq V] in
lemma both (e : u = x ∨ u = y) (f : v = x ∨ v = y) (ne : u ≠ v) : v ∈ G u := by
  rcases e with rfl|rfl <;> rcases f with rfl|rfl
  · contradiction
  · exact h.edge
  · exact (h.sym _ _).mp h.edge
  · contradiction

lemma either (c : conn D A) (wa : w ∈ A) (p : (A.erase w).Nonempty) :
    x ∈ A ∨ y ∈ A := by
  obtain ⟨a,ha⟩ := p
  obtain ⟨ne,am⟩ := mem_erase.mp ha
  by_contra no
  have step (u v : V) (hu : u ∈ A) (ev : v ∈ D u) (vw : v = w) : u = w := by
    subst v
    rcases h.tip ((h.dsym _ _).mp ev) with rfl|rfl
    · exact (no (.inl hu)).elim
    · exact (no (.inr hu)).elim
  have e := c (fun z => decide (z = w)) (fun u v hu hv ev =>
    decide_eq_decide.mpr ⟨step v u hv ((h.dsym _ _).mp ev),step u v hu ev⟩) a w am wa
  simp [ne] at e

lemma project (c : conn D A) : conn G (A.erase w) := by
  intro f eq a b ha hb
  let g (z : V) := if z = w then (if x ∈ A then f x else f y) else f z
  have aux (u : V) (hu : u ∈ A) (e : u ∈ D w) : g w = g u := by
    rcases h.tip e with rfl|rfl
    · simp [g,hu]
    by_cases hx : x ∈ A
    · simp only [g,h.yw,if_false,if_true,hx]
      exact eq _ _ (mem_erase.mpr ⟨h.xw,hx⟩) (mem_erase.mpr ⟨h.yw,hu⟩) h.edge
    · simp [g,hx]
  have step (u v : V) (hu : u ∈ A) (hv : v ∈ A) (e : v ∈ D u) : g u = g v := by
    by_cases hw : u = w
    · subst u; exact aux v hv e
    by_cases kw : v = w
    · subst v; exact (aux u hu ((h.dsym _ _).mp e)).symm
    have oe : v ∈ G u := by simpa [h.mem,hw,kw] using e
    simpa [g,hw,kw] using eq _ _ (mem_erase.mpr ⟨hw,hu⟩) (mem_erase.mpr ⟨kw,hv⟩) oe
  simpa [g,(mem_erase.mp ha).1,(mem_erase.mp hb).1] using
    c g step a b (mem_erase.mp ha).2 (mem_erase.mp hb).2

lemma project_adj (c : conn D A) (p : (A.erase w).Nonempty)
    (a : adj D A u) (ua : u ∉ A) (uw : u ≠ w) : adj G (A.erase w) u := by
  obtain ⟨v,hv,e⟩ := a
  by_cases vw : v = w
  · subst v
    have t := h.tip e
    rcases h.either c hv p with m|m
    · exact ⟨x,mem_erase.mpr ⟨h.xw,m⟩,h.both (.inl rfl) t (by rintro rfl; contradiction)⟩
    · exact ⟨y,mem_erase.mpr ⟨h.yw,m⟩,h.both (.inr rfl) t (by rintro rfl; contradiction)⟩
  exact ⟨v,mem_erase.mpr ⟨vw,hv⟩,by simpa [h.mem,uw,vw] using e⟩

end Ear

def fee (A B : Finset V) (x y : V) : ℕ :=
  if x ∈ A ∧ y ∈ B ∨ x ∈ B ∧ y ∈ A then 1 else 0

def load (A B : Finset V) : List (V × V) → ℕ
  | [] => 0
  | (x,y)::L => fee A B x y + load A B L

def Common (G : V → Finset V) (A B T : Finset V) :=
  ∀ u ∈ T, u ∉ A ∧ u ∉ B ∧ adj G A u ∧ adj G B u

/-- Each list entry reserves room for a future common neighbour. -/
structure Safe (G : V → Finset V) (L : List (V × V)) (k : ℕ := 2) : Prop where
  edges : ∀ e ∈ L, e.2 ∈ G e.1
  bound : ∀ A B T : Finset V, A.Nonempty → B.Nonempty → conn G A → conn G B →
    Disjoint A B → Common G A B T → T.card + load A B L ≤ k

variable {L : List (V × V)} {k : ℕ}

lemma Safe.thin (s : Safe G L k) : Thin G k := by
  intro A B T ca cb d t
  rcases T.eq_empty_or_nonempty with rfl|⟨u,hu⟩
  · simp
  obtain ⟨_,_,⟨a,ha,_⟩,⟨b,hb,_⟩⟩ := t _ hu
  exact (Nat.le_add_right _ _).trans (s.bound _ _ _ ⟨a,ha⟩ ⟨b,hb⟩ ca cb d t)

lemma Safe.tail (s : Safe G ((x,y)::L) k) : Safe G L k := by
  refine ⟨fun e he => s.edges _ (List.mem_cons_of_mem _ he),?_⟩
  intro A B T a b ca cb d t
  have h := s.bound A B T a b ca cb d t
  rw [load] at h
  omega

lemma Safe.turn (s : Safe G ((x,y)::L) k) (sym : Sym G) : Safe G ((y,x)::L) k := by
  refine ⟨?_,?_⟩
  · intro e he
    rcases List.mem_cons.mp he with rfl|h
    · exact (sym _ _).mp (s.edges _ List.mem_cons_self)
    · exact s.tail.edges _ h
  intro A B T a b ca cb d t
  have eq : fee A B y x = fee A B x y := by unfold fee; split_ifs <;> tauto
  rw [load,eq,← load]
  exact s.bound A B T a b ca cb d t

lemma load_rev (A B : Finset V) (L : List (V × V)) : load B A L = load A B L := by
  induction L with
  | nil => rfl
  | cons e L ih =>
    rcases e with ⟨x,y⟩
    rw [load,load,ih]
    simp [fee,or_comm]

lemma load_erase (h : Ear G D x y w) (e : ∀ z ∈ L, z.2 ∈ G z.1) :
    load (A.erase w) (B.erase w) L = load A B L := by
  induction L with
  | nil => rfl
  | cons z L ih =>
    rcases z with ⟨a,b⟩
    have ab : b ∈ G a := e _ List.mem_cons_self
    have aw : a ≠ w := by rintro rfl; exact h.iso _ ((h.sym _ _).mp ab)
    have bw : b ≠ w := by rintro rfl; exact h.iso _ ab
    rw [load,load,ih (fun z hz => e _ (List.mem_cons_of_mem _ hz))]
    simp [fee,aw,bw]

lemma load_single (h : Ear G D x y w) (e : ∀ z ∈ L, z.2 ∈ G z.1) :
    load {w} B L = 0 := by
  induction L with
  | nil => rfl
  | cons z L ih =>
    rcases z with ⟨a,b⟩
    have ab : b ∈ G a := e _ List.mem_cons_self
    have aw : a ≠ w := by rintro rfl; exact h.iso _ ((h.sym _ _).mp ab)
    have bw : b ≠ w := by rintro rfl; exact h.iso _ ab
    rw [load,ih (fun z hz => e _ (List.mem_cons_of_mem _ hz))]
    simp [fee,aw,bw]

lemma lone (h : Ear G D x y w) (s : Safe G L k) (d : Disjoint {w} B)
    (t : Common D {w} B T) : T.card + load {w} B ((x,w)::(y,w)::L) ≤ 2 := by
  have proj (a) (ha : a ∈ T) : a ∈ ({x,y} : Finset V) ∧ a ∉ B := by
    obtain ⟨_,n,⟨b,bw,e⟩,_⟩ := t _ ha
    rw [mem_singleton.mp bw] at e
    exact ⟨by simpa using h.tip e,n⟩
  have wB := disjoint_left.mp d (mem_singleton_self _)
  rw [load,load,load_single h s.edges]
  by_cases xb : x ∈ B <;> by_cases yb : y ∈ B
  · have sub : T ⊆ ∅ := fun a ha => by
      have z := proj _ ha
      simp only [mem_insert,mem_singleton] at z
      grind
    have le := card_le_card sub
    simp [fee,xb,yb,wB] at le ⊢
    omega
  · have sub : T ⊆ {y} := fun a ha => by
      have z := proj _ ha
      simp only [mem_insert,mem_singleton] at z ⊢
      grind
    have le := card_le_card sub
    simp [fee,xb,yb,wB] at le ⊢
    omega
  · have sub : T ⊆ {x} := fun a ha => by
      have z := proj _ ha
      simp only [mem_insert,mem_singleton] at z ⊢
      grind
    have le := card_le_card sub
    simp [fee,xb,yb,wB] at le ⊢
    omega
  · have le := card_le_card (show T ⊆ {x,y} from fun a ha => (proj _ ha).1)
    simpa [fee,xb,yb,wB,h.distinct] using le


lemma change_fee (h : Ear G D x y w) (ca : conn D A) (cb : conn D B)
    (p : (A.erase w).Nonempty) (q : (B.erase w).Nonempty)
    (d : Disjoint A B) (t : Common D A B T) :
    T.card + (fee A B x w + fee A B y w) ≤ (T.erase w).card + fee A B x y := by
  have ux : x ∈ A → x ∉ B := fun hz => disjoint_left.mp d hz
  have uy : y ∈ A → y ∉ B := fun hz => disjoint_left.mp d hz
  have uw : w ∈ A → w ∉ B := fun hz => disjoint_left.mp d hz
  by_cases wt : w ∈ T
  · obtain ⟨wa,wb,⟨a,ha,e⟩,⟨b,hb,f⟩⟩ := t _ wt
    have a' := h.tip ((h.dsym _ _).mp e)
    have b' := h.tip ((h.dsym _ _).mp f)
    have c : x ∈ A ∧ y ∈ B ∨ x ∈ B ∧ y ∈ A := by grind
    rw [← card_erase_add_one wt]
    simp [fee,wa,wb,c]
  rw [erase_eq_of_notMem wt]
  have ha := fun m => h.either ca m p
  have hb := fun m => h.either cb m q
  unfold fee
  split_ifs <;> grind

theorem Safe.reserve (s : Safe G ((x,y)::L) k) (h : Ear G D x y w) (hk : 2 ≤ k) :
    Safe D ((x,w)::(y,w)::L) k := by
  refine ⟨?_,?_⟩
  · intro e he
    simp only [List.mem_cons] at he
    rcases he with rfl|rfl|he
    · exact (h.mem _ _).mpr (.inr (.inr ⟨rfl,.inl rfl⟩))
    · exact (h.mem _ _).mpr (.inr (.inr ⟨rfl,.inr rfl⟩))
    · exact h.old (s.tail.edges _ he)
  intro A B T a b ca cb d t
  have eq (M : Finset V) (m : M.Nonempty) (e : M.erase w = ∅) : M = {w} := by
    have all : ∀ z ∈ M, z = w := by
      intro z hz
      by_contra ne
      exact notMem_empty _ (e ▸ mem_erase.mpr ⟨ne,hz⟩)
    obtain ⟨v,hv⟩ := m
    rw [all v hv] at hv
    exact Subset.antisymm (fun z hz => mem_singleton.mpr (all z hz)) (singleton_subset_iff.mpr hv)
  rcases (A.erase w).eq_empty_or_nonempty with p|p
  · rw [eq A a p] at d t ⊢
    exact (lone h s.tail d t).trans hk
  rcases (B.erase w).eq_empty_or_nonempty with q|q
  · rw [eq B b q] at d t ⊢
    rw [load_rev]
    refine (lone h s.tail d.symm (fun z hz => by
      obtain ⟨j,k,m,n⟩ := t z hz
      exact ⟨k,j,n,m⟩)).trans hk
  have old := s.bound _ _ (T.erase w) p q (h.project ca) (h.project cb)
    (d.mono (erase_subset ..) (erase_subset ..)) (by
      intro u hu
      obtain ⟨uw,ut⟩ := mem_erase.mp hu
      obtain ⟨ua,ub,eu,fu⟩ := t u ut
      exact ⟨fun m => ua (mem_erase.mp m).2, fun m => ub (mem_erase.mp m).2,
        h.project_adj ca p eu ua uw,h.project_adj cb q fu ub uw⟩)
  rw [load_erase h s.edges,load] at old
  rw [load,load]
  have le := change_fee h ca cb p q d t
  omega

theorem Safe.ear (s : Safe G ((x,y)::L)) (h : Ear G D x y w) :
    Safe D ((x,w)::(y,w)::L) := s.reserve h le_rfl

end Cover.Voltage.Strip

module
public import PlanarCover.Seed
/-! A root graph on at most k vertices can reserve one outgoing
edge per vertex. No orientation of the other edges is required. -/
@[expose] public section
namespace Cover.Voltage.Strip
open Finset Five
variable {V : Type} [DecidableEq V] {d : Net V} {k : ℕ} {L : List V}

def stars (p : V → V) (L : List V) := L.map fun x => (x,p x)

lemma star_load (p : V → V) (a b : Finset V) (j : L.Nodup) :
    load a b (stars p L) = ∑ x ∈ L.toFinset, fee a b x (p x) := by
  induction L with
  | nil => simp [stars,load]
  | cons x l ih =>
    obtain ⟨m,z⟩ := List.nodup_cons.mp j
    rw [List.toFinset_cons,sum_insert (by simpa using m)]
    exact congrArg (_ + ·) (ih z)

lemma reserve_stars (p : V → V) (j : L.Nodup) (size : d.live.card ≤ k)
    (e : ∀ x ∈ L.toFinset, p x ∈ d.G x) : Safe d.G (stars p L) k := by
  refine ⟨?_,?_⟩
  · intro z h
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
    exact e x (List.mem_toFinset.mpr hx)
  intro A B T _ _ _ _ _ t
  have ts : T ⊆ d.live := by
    intro v hv
    obtain ⟨_,_,⟨w,_,i⟩,_⟩ := t _ hv
    exact d.present _ _ ((d.sym _ _).mp i)
  have ls : L.toFinset ⊆ d.live := fun v hv => d.present _ _ (e v hv)
  rw [star_load p _ _ j]
  have b : ∑ x ∈ L.toFinset, fee A B x (p x) ≤ (d.live \ T).card := by
    calc
      _ ≤ ∑ x ∈ d.live, fee A B x (p x) :=
        sum_le_sum_of_subset_of_nonneg ls (by intros; omega)
      _ ≤ ∑ x ∈ d.live, if x ∉ T then 1 else 0 := by
        apply sum_le_sum
        intro x _
        by_cases m : x ∈ T
        · obtain ⟨l,h,_⟩ := t x m
          simp [fee,l,h]
        simp only [fee,if_pos (show x ∉ T from m)]
        split <;> simp
      _ = _ := by rw [← sum_filter,filter_notMem_eq_sdiff]; simp
  rw [card_sdiff_of_subset ts] at b
  have := card_le_card ts
  omega

/-- Start from an arbitrary live graph on at most k vertices.
The list order is immaterial. The final vertex set is fixed in
advance, with unused vertices isolated until their insertion. -/
inductive Raised (k : ℕ) : Net V → List (V × V) → Prop
  | base {d : Net V} (p : V → V) (l : List V) (j : l.Nodup)
      (h : d.live.card ≤ k) (e : ∀ x ∈ l.toFinset, p x ∈ d.G x) :
      Raised k d (stars p l)
  | shuffle {d : Net V} {L M : List (V × V)} (h : Raised k d L) (p : L.Perm M) :
      Raised k d M
  | discard {d : Net V} {x y : V} {L : List (V × V)} (h : Raised k d ((x,y)::L)) :
      Raised k d L
  | grow {d e : Net V} {x y w : V} {L : List (V × V)} (h : Raised k d ((x,y)::L))
      (fresh : w ∉ d.live) (g : e.G = plus d.G x y w) (live : e.live = insert w d.live) :
      Raised k e ((x,w)::(y,w)::L)

lemma fee_perm (A B : Finset V) {L M : List (V × V)} (p : L.Perm M) :
    load A B L = load A B M := by
  induction p with
  | nil => rfl
  | cons e _ ih => rw [load,load,ih]
  | swap => simp only [load]; omega
  | trans _ _ a b => exact a.trans b

lemma Raised.safe {L : List (V × V)} (h : Raised k d L) (hk : 2 ≤ k) : Safe d.G L k := by
  induction h with
  | base p l j n e => exact reserve_stars p j n e
  | shuffle _ p ih =>
    refine ⟨fun _ he => ih.edges _ (p.mem_iff.mpr he),?_⟩
    intro A B T a b ca cb dis z
    rw [← fee_perm A B p]
    exact ih.bound _ _ _ a b ca cb dis z
  | discard _ ih => exact ih.tail
  | grow _ nw g _ ih =>
    rw [g]
    exact ih.reserve (new_ear ih nw) hk

variable [Fintype V]

def InFamily (G : V → Finset V) (k : ℕ) :=
  ∃ d : Net V, d.G = G ∧ d.live = univ ∧ Raised k d []

lemma InFamily.sound (hk : 2 ≤ k) {G : V → Finset V} (g : InFamily G k) :
    SimpleConnected G ∧ Excludes G (k+1) := by
  obtain ⟨d,rfl,e,h⟩ := g
  exact full (h.safe hk) (by rw [e,card_univ])

lemma next_reserved {L : List (V × V)} {x y : V} (hk : 2 ≤ k)
    (s : Safe d.G ((x,y)::L) k) (le : d.live.card < Fintype.card V) :
    ∃ (e : Net V) (w : V), Ext d e 1 ∧ Safe e.G ((x,w)::(y,w)::L) k ∧
      (Raised k d ((x,y)::L) → Raised k e ((x,w)::(y,w)::L)) ∧
      ∀ f : V → ℚ, E e.G f = E d.G f + 2*(f x-f w)^2 + 2*(f y-f w)^2 := by
  obtain ⟨w,nw⟩ := room le
  have h : y ∈ d.G x := s.edges _ List.mem_cons_self
  obtain ⟨e,g,a,l,_⟩ := extend_net s nw (d.level x) (by omega) (by omega)
    (d.lip _ _ ((d.sym _ _).mp h)) (d.lip _ _ h)
  have eq : e.live = insert w d.live := by
    symm
    exact eq_of_subset_of_card_le (insert_subset l a.sub)
      (by rw [card_insert_of_notMem nw,a.count])
  exact ⟨e,w,a,g ▸ s.reserve (new_ear s nw) hk,fun h' => h'.grow nw g eq,
    by rw [g]; exact growth s nw⟩

end Cover.Voltage.Strip

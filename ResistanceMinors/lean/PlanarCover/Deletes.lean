module
public import PlanarCover.Dominating
/-! Deleting the kernel edges on one pair of height levels. -/
@[expose] public section
noncomputable section
namespace Cover.Voltage.Slabs
open Finset Five
variable {V : Type} [DecidableEq V] {G H : V → Finset V}
variable {A B X Y K : Finset V} {m k p i j : ℕ} {r : V → ℕ} {x y : V}

def cut (G : V → Finset V) (X : Finset V) (x : V) :=
  (G x).filter fun y => ¬(x ∈ X ∧ y ∈ X)

lemma cut_sub (G : V → Finset V) (X : Finset V) : Subgraph (cut G X) G :=
  fun _ => filter_subset _ _

lemma cut_clean (g : Clean G) (X : Finset V) : Clean (cut G X) := by
  refine ⟨fun x h => g.1 x (cut_sub G X x h),fun x y => ?_⟩
  simp only [cut,mem_filter,g.2 x y,and_comm]

omit [DecidableEq V] in
lemma conn_up (s : Subgraph H G) (c : conn H A) : conn G A :=
  fun f e => c f (fun _ _ a b t => e _ _ a b (s _ t))

omit [DecidableEq V] in
lemma thin_down (s : Subgraph H G) (t : Thin G k) : Thin H k := by
  intro A B X a b d e
  refine t A B X (conn_up s a) (conn_up s b) d ?_
  intro x hx
  obtain ⟨l,m,⟨u,hu,j⟩,⟨v,hv,g⟩⟩ := e _ hx
  exact ⟨l,m,⟨u,hu,s _ j⟩,v,hv,s _ g⟩

lemma conn_cut (c : conn G A) (d : Disjoint A X) : conn (cut G X) A := by
  intro f e
  apply c
  intro x y a b h
  exact e _ _ a b (mem_filter.mpr ⟨h,fun q => disjoint_left.mp d a q.1⟩)

structure Heights (G : V → Finset V) (A B : Finset V) (r : V → ℕ) (d : ℕ) : Prop where
  root : ∀ x ∈ A, r x = 0
  top : ∀ x ∈ B, d ≤ r x
  lip : ∀ x, ∀ y ∈ G x, r y ≤ r x+1

def slice (r : V → ℕ) (K : Finset V) (i : ℕ) :=
  K.filter fun x => 2*i+1 ≤ r x ∧ r x ≤ 2*i+2

omit [DecidableEq V] in
lemma separates (h : i ≠ j) : Disjoint (slice r K i) (slice r K j) := by
  refine disjoint_left.mpr fun x e f => ?_
  have a := (mem_filter.mp e).2
  have b := (mem_filter.mp f).2
  omega

lemma many (r : V → ℕ) (size : K.card < 4*k) (pos : 0 < m) :
    ∃ J ⊆ range (2*m-1), m ≤ J.card ∧ ∀ i ∈ J, (slice r K i).card*m ≤ 4*k := by
  let I := range (2*m-1)
  let S := I.filter fun i => 4*k < (slice r K i).card*m
  refine ⟨I \ S,sdiff_subset,?_,?_⟩
  · have inc : S.biUnion (slice r K) ⊆ K := by
      intro v hx
      obtain ⟨i,_,e⟩ := mem_biUnion.mp hx
      exact (mem_filter.mp e).1
    have n : ∑ i ∈ S, (slice r K i).card < 4*k := by
      have e : (S.biUnion (slice r K)).card = ∑ i ∈ S, (slice r K i).card :=
        card_biUnion (fun i _ j _ h => separates h)
      rw [← e]
      exact (card_le_card inc).trans_lt size
    have a : S.card * (4*k) ≤ (∑ i ∈ S, (slice r K i).card)*m := by
      rw [sum_mul]
      simpa using sum_le_sum (s := S) (f := fun _ => 4*k) (g := fun i => (slice r K i).card*m)
        (fun i h => (mem_filter.mp h).2.le)
    have t : S.card < m := by
      apply Nat.lt_of_mul_lt_mul_right
      exact a.trans_lt ((Nat.mul_lt_mul_of_pos_right n pos).trans_eq (mul_comm _ _))
    have z : S ⊆ I := filter_subset _ _
    rw [card_sdiff_of_subset z,show I.card = 2*m-1 by simp [I]]
    omega
  · intro i h
    obtain ⟨u,v⟩ := mem_sdiff.mp h
    exact le_of_not_gt (fun j => v (mem_filter.mpr ⟨u,j⟩))

variable [Fintype V]

lemma slice_trial (cl : Clean G) (th : Thin G k) (pos : 3 ≤ p)
    (ca : conn G A) (na : A.Nonempty) (cb : conn G B) (nb : B.Nonempty)
    (d : Disjoint A B) (h : Heights G A B r (4*m)) (i : ℕ) (hi : i ∈ range (2*m-1)) :
    Price (cut G (slice r (kernel G p A B) i)) A B (46*p*k) := by
  rw [mem_range] at hi
  let X := slice r (kernel G p A B) i
  let H := cut G X
  let P := track H p A B
  have sub : Subgraph H G := cut_sub _ _
  have cl' := cut_clean cl X
  have ca' : conn H A := conn_cut ca (disjoint_left.mpr fun _ e m =>
    (mem_sdiff.mp (mem_filter.mp m).1).2 e)
  have cb' : conn H B := conn_cut cb (disjoint_left.mpr fun _ e m =>
    (mem_sdiff.mp (kernel_sub G p A B (mem_filter.mp m).1)).2 e)
  have con : conn H P := (grows H p A _).connected cl'.2 (by omega) ca'
  have below (x y) (px : x ∈ P) (py : y ∈ P) (g : y ∈ H x) (u : r x ≤ 2*i+1) :
      r y ≤ 2*i+1 := by
    by_contra! t
    have le := h.lip x y (sub _ g)
    have l : r x = 2*i+1 := by omega
    have q : r y = 2*i+2 := by omega
    have j (z) (a : z ∈ P) (b : 2*i+1 ≤ r z) (w : r z ≤ 2*i+2) : z ∈ X := by
      refine mem_filter.mpr ⟨kernel_mono sub (mem_sdiff.mpr ⟨a,?_⟩),b,w⟩
      intro v
      have := h.root _ v
      omega
    exact (mem_filter.mp g).2 ⟨j x px l.ge (by omega),j y py (by omega) q.le⟩
  apply inactive cl' (thin_down sub th) pos ca' na cb' nb d
  rintro ⟨x,hx,y,hy,e⟩
  let c := fun x => decide (r x ≤ 2*i+1)
  have eq (u v) (hu : u ∈ P) (hv : v ∈ P) (g : v ∈ H u) : c u = c v := by
    exact decide_eq_decide.mpr ⟨below _ _ hu hv g,below _ _ hv hu ((cl'.2 _ _).mp g)⟩
  obtain ⟨a,ha⟩ := na
  have f := con c eq _ x (track_seed H p A B ha) hx
  have l : r x ≤ 2*i+1 := by simpa [c,h.root _ ha] using f
  have z := h.lip x y (sub _ e)
  have u := h.top _ hy
  omega

end Cover.Voltage.Slabs
end


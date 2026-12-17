import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-! WOW II 394, with the explicit labels from the handoff. The definitions
use finite sets to express the extrema in catalogue definitions 2, 4 and 90. -/
namespace Wow394
open SimpleGraph Finset
section Invariants
variable {α : Type*} [Fintype α] [DecidableEq α] (H : SimpleGraph α) [DecidableRel H.Adj]

def Double (S : Finset α) : Prop :=
  ∀ v, v ∈ S ∨ 2 ≤ (S.filter (H.Adj v)).card
noncomputable def gamma := sInf {n | ∃ S : Finset α, Double H S ∧ S.card = n}

def ends (e : α × α) : Finset α := {e.1,e.2}
def Matching (M : Finset (α × α)) : Prop :=
  (∀ e ∈ M, H.Adj e.1 e.2) ∧ (M : Set (α × α)).PairwiseDisjoint ends
noncomputable def mu := sSup {n | ∃ M, Matching H M ∧ M.card = n}

def internal := (univ.filter (fun p : α × α =>
  H.Adj p.1 p.2 ∧ H.degree p.1 = 2 ∧ H.degree p.2 = 2)).card / 2

noncomputable def localInd (v : α) :=
  sSup {n | ∃ S : Finset α, S ⊆ H.neighborFinset v ∧
    (∀ x ∈ S, ∀ y ∈ S, ¬ H.Adj x y) ∧ S.card = n}

open Classical in
noncomputable def minimizers := univ.filter (fun v => ∀ w, localInd H v ≤ localInd H w)

omit [Fintype α] [DecidableRel H.Adj] in
lemma matchCap {M : Finset (α × α)} (hm : Matching H M)
    (N : Finset (α × α)) (hs : N ⊆ M) (A : Finset α)
    (ha : ∀ e ∈ N, e.1 ∈ A ∧ e.2 ∈ A) : N.card * 2 ≤ A.card := by
  have hdis : (N : Set (α × α)).PairwiseDisjoint ends :=
    fun _ ha _ hb => hm.2 (hs ha) (hs hb)
  have hh : N.biUnion ends ⊆ A := by
    intro x hx
    obtain ⟨e,he,hx⟩ := mem_biUnion.mp hx
    simp only [ends,mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl
    · exact (ha e he).1
    · exact (ha e he).2
  have ht := card_le_card hh
  rw [card_biUnion hdis, sum_congr (f := fun e => (ends e).card) (s₂ := N) (g := fun _ => 2) rfl
    (fun e he => card_pair (hm.1 e (hs he)).ne), sum_const, smul_eq_mul] at ht
  exact ht

end Invariants
abbrev V := Fin 16
def edges : List (V × V) :=
  [(0,1),(0,3),(0,6),(1,2),(1,4),(2,3),(3,5),(4,5),(4,6),
   (7,8),(7,10),(7,13),(8,9),(8,11),(9,10),(10,12),(11,12),(11,13),
   (0,14),(7,14),(14,15)]
def G := fromRel (fun u v : V => (u,v) ∈ edges)
instance : DecidableRel G.Adj := by unfold G; infer_instance

theorem connected : G.Connected := by
  rw [connected_iff_exists_forall_reachable]
  refine ⟨14, fun v => ?_⟩
  have down : ∀ x : V, x = 0 ∨ x = 7 ∨ ∃ y : V, G.Adj y x ∧ y.val < x.val := by decide +kernel
  induction v using WellFoundedLT.induction with
  | ind v ih =>
    rcases down v with rfl|rfl|⟨y,hy,hl⟩
    · exact (show G.Adj 14 0 by decide +kernel).reachable
    · exact (show G.Adj 14 7 by decide +kernel).reachable
    · exact (ih y hl).trans hy.reachable

def L : Finset V := {0,1,2,3,4,5,6}
def R : Finset V := {7,8,9,10,11,12,13}

-- If all neighbors except x,y lie in a singleton, every double
-- dominating set must select v or x or y. Allow x=y for a subdivider.
private lemma hit {S : Finset V} (hs : Double G S) (v x y z : V)
    (h : ∀ u, G.Adj v u → u = x ∨ u = y ∨ u = z) :
    v ∈ S ∨ x ∈ S ∨ y ∈ S := by
  by_contra! hn
  have ht := (hs v).resolve_left hn.1
  have inc : S.filter (G.Adj v) ⊆ {z} := by
    intro u hu
    obtain ⟨hu,ha⟩ := mem_filter.mp hu
    rcases h u ha with rfl|rfl|rfl
    · exact (hn.2.1 hu).elim
    · exact (hn.2.2 hu).elim
    · exact mem_singleton_self _
  have := card_le_card inc
  rw [card_singleton] at this
  omega

-- Orient the subdivided path from a selected core. Each of its three
-- edges needs the subdivision vertex or the farther endpoint.
private lemma pathCount (S : Finset V) (a b c d e f g : V)
    (root : b ∈ S ∨ a ∈ S ∨ e ∈ S)
    (cb : c ∈ S ∨ b ∈ S ∨ b ∈ S) (cd : c ∈ S ∨ d ∈ S ∨ d ∈ S)
    (fd : f ∈ S ∨ d ∈ S ∨ d ∈ S) (fe : f ∈ S ∨ e ∈ S ∨ e ∈ S)
    (ge : g ∈ S ∨ e ∈ S ∨ e ∈ S) (ga : g ∈ S ∨ a ∈ S ∨ a ∈ S) :
    4 ≤ (if a ∈ S then 1 else 0) + ((if b ∈ S then 1 else 0) +
      ((if c ∈ S then 1 else 0) + ((if d ∈ S then 1 else 0) +
      ((if e ∈ S then 1 else 0) + ((if f ∈ S then 1 else 0) +
      (if g ∈ S then 1 else 0)))))) := by
  simp only [or_self] at *
  grind

set_option maxHeartbeats 3000000 in
theorem domination : gamma G = 9 := by
  apply IsLeast.csInf_eq
  constructor
  · refine ⟨{0,1,3,4,7,8,10,11,15}, ?_, by decide⟩
    unfold Double
    decide +kernel
  · rintro _ ⟨S,hs,rfl⟩
    have hl : 4 ≤ (S ∩ L).card := by
      rw [inter_comm, ← filter_mem_eq_inter, card_filter]
      unfold L
      repeat rw [sum_insert (by decide)]
      rw [sum_singleton]
      exact pathCount S 0 1 2 3 4 5 6
        (hit hs 1 0 4 2 (by decide +kernel))
        (hit hs 2 1 1 3 (by decide +kernel))
        (hit hs 2 3 3 1 (by decide +kernel))
        (hit hs 5 3 3 4 (by decide +kernel))
        (hit hs 5 4 4 3 (by decide +kernel))
        (hit hs 6 4 4 0 (by decide +kernel))
        (hit hs 6 0 0 4 (by decide +kernel))
    have hr : 4 ≤ (S ∩ R).card := by
      rw [inter_comm, ← filter_mem_eq_inter, card_filter]
      unfold R
      repeat rw [sum_insert (by decide)]
      rw [sum_singleton]
      exact pathCount S 7 8 9 10 11 12 13
        (hit hs 8 7 11 9 (by decide +kernel))
        (hit hs 9 8 8 10 (by decide +kernel))
        (hit hs 9 10 10 8 (by decide +kernel))
        (hit hs 12 10 10 11 (by decide +kernel))
        (hit hs 12 11 11 10 (by decide +kernel))
        (hit hs 13 11 11 7 (by decide +kernel))
        (hit hs 13 7 7 11 (by decide +kernel))
    have h15 : (15:V) ∈ S := by
      rcases hs 15 with hx|hx
      · exact hx
      have h := hx.trans (card_le_card (filter_subset_filter (G.Adj 15) (subset_univ S)))
      have hu : (univ.filter (G.Adj 15)).card = 1 := by decide +kernel
      omega
    have hd : Disjoint (S ∩ L) (S ∩ R) :=
      Disjoint.mono inter_subset_right inter_subset_right (show Disjoint L R by decide +kernel)
    have hn : (15:V) ∉ S ∩ L ∪ S ∩ R := by simp [L,R]
    have inc : insert (15:V) (S ∩ L ∪ S ∩ R) ⊆ S :=
      insert_subset h15 (union_subset inter_subset_left inter_subset_left)
    have := card_le_card inc
    rw [card_insert_of_notMem hn,card_union_of_disjoint hd] at this
    omega

def pairs : Finset (V × V) := {(0,3),(1,2),(4,5),(7,10),(8,9),(11,12),(14,15)}

theorem matching : mu G = 7 := by
  apply IsGreatest.csSup_eq
  constructor
  · refine ⟨pairs, ⟨by decide +kernel, ?_⟩, by decide⟩
    have h : ∀ e ∈ pairs, ∀ f ∈ pairs, e ≠ f → Disjoint (ends e) (ends f) := by decide +kernel
    exact fun e he f hf => h e he f hf
  · rintro _ ⟨M,hm,rfl⟩
    let A := M.filter fun e => (14:V) ∈ ends e
    let B := M.filter fun e => ¬(14:V) ∈ ends e
    have ha : A.card ≤ 1 := by
      apply card_le_one.mpr
      intro e he f hf
      obtain ⟨eM,e14⟩ := mem_filter.mp he
      obtain ⟨fM,f14⟩ := mem_filter.mp hf
      by_contra hne
      exact disjoint_left.mp (hm.2 eM fM hne) e14 f14
    have split : ∀ x y, G.Adj x y → (14:V) ∉ ends (x,y) →
        (x ∈ L ∧ y ∈ L) ∨ (x ∈ R ∧ y ∈ R) := by decide +kernel
    have aux (e : V × V) (he : e ∈ B) := split e.1 e.2
      (hm.1 e (mem_filter.mp he).1) (mem_filter.mp he).2
    have hd : Disjoint L R := by decide +kernel
    have hl := matchCap G hm (B.filter fun e => e.1 ∈ L)
      (Subset.trans (filter_subset ..) (filter_subset ..)) L (by
        intro e he
        obtain ⟨hb,hh⟩ := mem_filter.mp he
        exact (aux e hb).resolve_right (fun h => disjoint_left.mp hd hh h.1))
    have hr := matchCap G hm (B.filter fun e => ¬e.1 ∈ L)
      (Subset.trans (filter_subset ..) (filter_subset ..)) R (by
        intro e he
        obtain ⟨hb,hh⟩ := mem_filter.mp he
        exact (aux e hb).resolve_left (fun h => hh h.1))
    have hm' : A.card + B.card = M.card := card_filter_add_card_filter_not _
    have := card_filter_add_card_filter_not (s := B) (fun e => e.1 ∈ L)
    have : L.card = 7 := by decide
    have : R.card = 7 := by decide
    omega

theorem neighborhood (v : V) : localInd G v = G.degree v := by
  have hz : ∀ v x y, G.Adj v x → G.Adj v y → ¬ G.Adj x y := by decide +kernel
  apply IsGreatest.csSup_eq
  constructor
  · exact ⟨G.neighborFinset v, Subset.rfl, fun x hx y hy =>
      hz v x y ((G.mem_neighborFinset v x).mp hx) ((G.mem_neighborFinset v y).mp hy),
      G.card_neighborFinset_eq_degree v⟩
  · rintro _ ⟨S,hs,_,rfl⟩
    exact (card_le_card hs).trans_eq (G.card_neighborFinset_eq_degree v)

theorem minimum : minimizers G = {15} := by
  ext v
  simp only [minimizers,mem_filter,mem_univ,true_and,neighborhood,mem_singleton]
  exact (show ∀ v : V, (∀ w, G.degree v ≤ G.degree w) ↔ v = 15 by decide +kernel) v

theorem counterexample : G.Connected ∧ 2 < Fintype.card V ∧ gamma G = 9 ∧ mu G = 7 ∧
    internal G = 0 ∧ minimizers G = {15} ∧ gamma G > mu G + internal G + (minimizers G).card := by
  have hi : internal G = 0 := by decide +kernel
  refine ⟨connected, by decide, domination, matching, hi, minimum, ?_⟩
  rw [domination,matching,hi,minimum,card_singleton]
  decide

theorem negation : ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (H : SimpleGraph α)
    [DecidableRel H.Adj], H.Connected → 2 < Fintype.card α →
      gamma H ≤ mu H + internal H + (minimizers H).card :=
  fun h => (not_le.mpr counterexample.2.2.2.2.2.2) (h V G connected (by decide))
end Wow394

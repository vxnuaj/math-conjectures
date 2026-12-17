import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic.FinCases

namespace Wow76
open SimpleGraph Finset
abbrev V := Fin 20
def block (v : V) := v.val / 4

def bridge (x y : V) : Prop := x.val < 4 ∧ y.val = 4 * (x.val+1)
instance (x y : V) : Decidable (bridge x y) := by unfold bridge; infer_instance

def G : SimpleGraph V := fromRel fun x y => block x = block y ∨ bridge x y
instance : DecidableRel G.Adj := by unfold G; infer_instance

theorem connected : G.Connected := by
  rw [connected_iff_exists_forall_reachable]
  refine ⟨0, fun v => ?_⟩
  have path : ∀ x : V, x = 0 ∨ ∃ y : V, G.Adj y x ∧ y.val < x.val := by decide +kernel
  induction v using WellFoundedLT.induction with
  | ind v ih =>
    rcases path v with rfl|⟨y,hy,hl⟩
    · exact Reachable.rfl
    · exact (ih y hl).trans hy.reachable

def triangles (H : SimpleGraph V) [DecidableRel H.Adj] (v : V) :=
  (univ.filter fun p : V × V => p.1 < p.2 ∧ H.Adj v p.1 ∧ H.Adj v p.2 ∧ H.Adj p.1 p.2).card

def multiplicity (H : SimpleGraph V) [DecidableRel H.Adj] :=
  (univ.filter fun v => ∀ w, triangles H w ≤ triangles H v).card

theorem edges : G.edgeFinset.card = 34 := by
  have h := G.two_mul_card_edgeFinset
  have hc : (univ.filter fun p : V × V => G.Adj p.1 p.2).card = 68 := by decide +kernel
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (h.trans hc)

set_option maxHeartbeats 2000000 in
theorem tri : ∀ v, triangles G v = 3 := by decide +kernel

theorem freq : multiplicity G = 20 := by
  simp [multiplicity,tri,V]

abbrev T (S : Finset V) := G.induce (S : Set V)

private lemma atMostTwo {S : Finset V} (h : (T S).IsTree) (i : ℕ) :
    (S.filter fun v => block v = i).card ≤ 2 := by
  let F := S.filter fun v => block v = i
  let C := h.isAcyclic.coloringTwo
  let f : ↥F → Fin 2 := fun x => C ⟨x.val,(mem_filter.mp x.property).1⟩
  have inj : Function.Injective f := by
    intro x y he
    by_contra hne
    have hx := (mem_filter.mp x.property).2
    have hy := (mem_filter.mp y.property).2
    have ha : G.Adj x.val y.val :=
      (fromRel_adj _ _ _).mpr ⟨fun h => hne (Subtype.ext h),Or.inl (Or.inl (hx.trans hy.symm))⟩
    exact C.valid (show (T S).Adj ⟨x.val,(mem_filter.mp x.property).1⟩
      ⟨y.val,(mem_filter.mp y.property).1⟩ from ha) he
  simpa only [Fintype.card_coe,Fintype.card_fin,F] using Fintype.card_le_of_injective f inj

private lemma exitBlock {S : Finset V} {x y : (S : Set V)} (p : (T S).Walk x y)
    (ho : block x.val ≠ 0) (hne : block x.val ≠ block y.val) :
    ∃ z ∈ S, block z = 0 ∧ z.val+1 = block x.val := by
  induction p with
  | nil => exact (hne rfl).elim
  | @cons a b c hab _ ih =>
    by_cases h : block a.val = block b.val
    · rw [h] at ho hne ⊢
      exact ih ho hne
    change G.Adj a.val b.val at hab
    rw [G,fromRel_adj] at hab
    rcases hab.2 with (he|he)|(he|he)
    · contradiction
    · unfold bridge at he; unfold block at ho; omega
    · exact (h he.symm).elim
    · exact ⟨b.val,b.property, by unfold bridge at he; unfold block; omega⟩

theorem upper (S : Finset V) (h : (T S).IsTree) : S.card ≤ 6 := by
  have hcard := card_le_mul_card_image (f := block) S 2 (fun i _ => atMostTwo h i)
  suffices (S.image block).card ≤ 3 by omega
  by_cases hs : (S.image block).card ≤ 1
  · omega
  let B := S.filter (fun v => block v = 0)
  have sub : S.image block ⊆ insert 0 (B.image fun v => v.val+1) := by
    intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    by_cases ho : block x = 0
    · exact mem_insert.mpr (Or.inl ho)
    have ex : ∃ y ∈ S, block x ≠ block y := by
      by_contra! he
      apply hs
      apply card_le_one.mpr
      intro i hi j hj
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hj
      exact (he a ha).symm.trans (he b hb)
    obtain ⟨y,hy,hne⟩ := ex
    obtain ⟨p⟩ := h.connected.preconnected (⟨x,hx⟩ : (S : Set V)) ⟨y,hy⟩
    obtain ⟨z,hz,hc,he⟩ := exitBlock p ho hne
    exact mem_insert.mpr (Or.inr (mem_image.mpr ⟨z,mem_filter.mpr ⟨hz,hc⟩,he⟩))
  exact (card_le_card sub).trans ((card_insert_le ..).trans
    (Nat.add_le_add_right (card_image_le.trans (atMostTwo h 0)) 1))

def path : Finset V := {0,1,4,5,8,9}

theorem attained : path.card = 6 ∧ (T path).IsTree := by
  have hsize : path.card = 6 := by decide
  refine ⟨hsize, isTree_iff_connected_and_card.mpr ⟨?_,?_⟩⟩
  · rw [connected_iff_exists_forall_reachable]
    refine ⟨⟨0,by decide⟩, fun v => ?_⟩
    have down : ∀ x : (path : Set V), x.val = 0 ∨
        ∃ y : (path : Set V), (T path).Adj y x ∧ y.val.val < x.val.val := by decide +kernel
    induction v using WellFoundedLT.induction with
    | ind v ih =>
      rcases down v with he | ⟨y,hy,hl⟩
      · have : v = ⟨0,by decide⟩ := Subtype.ext he
        rw [this]
      · exact (ih y hl).trans hy.reachable
  · have he := (T path).two_mul_card_edgeFinset
    have hc : (univ.filter fun p : ↥path × ↥path =>
        (T path).Adj p.1 p.2).card = 10 := by decide +kernel
    have heq : 2 * (T path).edgeFinset.card = 10 := he.trans hc
    have ho : Fintype.card ↥(path : Set V) = 6 := by decide +kernel
    rw [Nat.card_eq_fintype_card, ← edgeFinset_card, Nat.card_eq_fintype_card,
      ho]
    omega

noncomputable def treeMaximum (H : SimpleGraph V) :=
  sSup {k | ∃ S : Finset V, (H.induce (S : Set V)).IsTree ∧ S.card = k}

theorem maximum : treeMaximum G = 6 := by
  exact IsGreatest.csSup_eq (show IsGreatest {k | ∃ S : Finset V, (T S).IsTree ∧ S.card = k} 6 from
    ⟨⟨path,attained.2,attained.1⟩, by rintro _ ⟨S,h,rfl⟩; exact upper S h⟩)

theorem counterexample : G.Connected ∧ treeMaximum G = 6 ∧ G.edgeFinset.card = 34 ∧
    multiplicity G = 20 ∧
    treeMaximum G * (2 * G.edgeFinset.card / Fintype.card V) < multiplicity G := by
  refine ⟨connected,maximum,edges,freq,?_⟩
  rw [maximum,edges,freq,Fintype.card_fin]
  decide

end Wow76

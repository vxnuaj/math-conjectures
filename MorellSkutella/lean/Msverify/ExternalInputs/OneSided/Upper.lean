/- E04, the weak DAG form. Use a closed communicating class of routings. -/
import Msverify.ExternalInputs.OneSided.Moves

namespace Msverify.OneSided
open EstablishedBounds.Splice Relation

variable {V A I : Type*} {tail head : A → V} {s t v : V} {b : I → V}

variable [Fintype I] [DecidableEq A] (d : I → ℝ) (x : A → ℝ)

def Up (P Q : Routing tail head s b) : Prop :=
  ∃ i l r, Replace P Q i l r ∧ ∀ a ∈ r, routingLoad tail head d P a ≤ x a

def Spare (P : Routing tail head s b) (v : V) : Prop :=
  ∃ r, ArcWalk tail head s v r ∧ ∀ a ∈ r, routingLoad tail head d P a ≤ x a

namespace Up
variable {d x} {P Q : Routing tail head s b}
  (C : Sink (Up d x (tail := tail) (head := head) (s := s) (b := b)))

def Inside (v : V) : Prop := ∃ P ∈ C.members, Spare d x P v

theorem immobile (hd : ∀ i, 0 < d i)
    (hp : P ∈ C.members) (hq : Q ∈ C.members) {a : A}
    (ha : ¬Inside C (tail a) ∨ ¬Inside C (head a)) :
    routingLoad tail head d P a = routingLoad tail head d Q a := by
  apply neg_injective
  apply C.equal hp hq (fun R => -routingLoad tail head d R a)
  rintro R T hr ⟨i,l,r,h,hf⟩
  have hn : a ∉ r := by
    intro hmem
    obtain ⟨v,_,hw⟩ := h.old
    obtain ⟨u,w,he,ht,hh,_⟩ := split_arc hw hmem
    subst r
    rcases ha with ht'|hh'
    · exact ht' ⟨R,hr,u,ht,fun e he => hf e (List.mem_append_left _ he)⟩
    apply hh'
    refine ⟨R,hr,u ++ [a],hh,fun e he => hf e ?_⟩
    simp at he ⊢
    tauto
  have H := h.change d a
  rw [if_neg hn] at H
  split at H <;> linarith [hd i]

theorem exit (hd : ∀ i, 0 < d i) (hp : P ∈ C.members) {a : A}
    (hu : Inside C (tail a)) (hv : ¬Inside C (head a)) :
    x a < routingLoad tail head d P a := by
  obtain ⟨Q,hq,l,hw,hf⟩ := hu
  rw [immobile C hd hp hq (Or.inr hv)]
  by_contra! hle
  refine hv ⟨Q,hq,l ++ [a],arcWalk_append _ _ hw
    (show ArcWalk tail head (tail a) (head a) [a] from ⟨rfl,rfl⟩),?_⟩
  intro e he
  simp at he
  rcases he with h|rfl
  · exact hf _ h
  exact hle

theorem entry (hg : IsRankedDAG tail head) (ht : ∀ i, b i ≠ s)
    (hd : ∀ i, 0 < d i) (hp : P ∈ C.members) {a : A}
    (hu : ¬Inside C (tail a)) (hv : Inside C (head a)) :
    routingLoad tail head d P a = 0 := by
  obtain ⟨Q,hq,r,hw,hf⟩ := hv
  rw [immobile C hd hp hq (Or.inl hu)]
  refine le_antisymm ?_ (routingLoad_nonneg _ _ (fun i => (hd i).le) Q a)
  by_contra! hpos
  obtain ⟨i,hi⟩ := used d hpos
  obtain ⟨u,_,_,_,hh⟩ := (full (Q i)).split hi
  obtain ⟨T,h⟩ := replace hg ht hh hw
  have ht' := C.closed hq ⟨i,_,_,h,hf⟩
  have hn : a ∉ r := by
    intro hmem
    obtain ⟨w,z,he,hz,_⟩ := split_arc hw hmem
    subst r
    exact hu ⟨Q,hq,w,hz,fun e he => hf _ (List.mem_append_left _ he)⟩
  have H := h.change d a
  rw [if_neg hn,if_pos (by simp),immobile C hd hq ht' (Or.inl hu)] at H
  linarith [hd i]

variable [Fintype V] [Fintype A] [DecidableEq V]

theorem closed (hg : IsRankedDAG tail head) (ht : ∀ i, b i ≠ s)
    (hd : ∀ i, 0 < d i) (hx : FractionalMultiflow tail head s b d x)
    (a : A) (hu : Inside C (tail a)) : Inside C (head a) := by
  classical
  by_contra hv
  let S := Finset.univ.filter (Inside C)
  have hs (z) : z ∈ S ↔ Inside C z := by simp [S]
  obtain ⟨R,hr⟩ := C.inhabited
  have h1 : (∑ e ∈ outCut tail head S, x e) <
      ∑ e ∈ outCut tail head S, routingLoad tail head d R e := by
    apply Finset.sum_lt_sum_of_nonempty
    · exact ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hs _).mpr hu,mt (hs _).mp hv⟩⟩
    intro e he
    obtain ⟨_,he1,he2⟩ := Finset.mem_filter.mp he
    exact exit C hd hr ((hs _).mp he1) (mt (hs _).mpr he2)
  have h2 : (∑ e ∈ inCut tail head S, routingLoad tail head d R e) ≤
      ∑ e ∈ inCut tail head S, x e := by
    apply Finset.sum_le_sum
    intro e he
    obtain ⟨_,he1,he2⟩ := Finset.mem_filter.mp he
    rw [entry C hg ht hd hr (mt (hs _).mpr he1) ((hs _).mp he2)]
    exact hx.1 e
  linarith [cut hx R S]

theorem endpoint (hg : IsRankedDAG tail head) (ht : ∀ i, b i ≠ s)
    (hd : ∀ i, 0 < d i) (hx : FractionalMultiflow tail head s b d x)
    (i : I) : Inside C (b i) := by
  obtain ⟨R,hr⟩ := C.inhabited
  have h (l) (u w : V) (hl : ArcWalk tail head u w l) (hu : Inside C u) : Inside C w := by
    induction l generalizing u with
    | nil => exact (show u = w from hl) ▸ hu
    | cons a l ih =>
      exact ih _ hl.2 (closed C hg ht hd hx a ((show tail a = u from hl.1) ▸ hu))
  exact h _ s _ (full (R i)).1 ⟨R,hr,[],rfl,by simp⟩

theorem covers (hg : IsRankedDAG tail head) (ht : ∀ i, b i ≠ s)
    (hd : ∀ i, 0 < d i) (hx : FractionalMultiflow tail head s b d x)
    {D : ℝ} (hm : ∀ i, d i ≤ D) (hp : P ∈ C.members)
    (i : I) (a : A) (ha : a ∈ (P i).arcs) : routingLoad tail head d P a ≤ x a + D := by
  obtain ⟨R,hr,r,hw,hf⟩ := endpoint C hg ht hd hx i
  obtain ⟨T,h⟩ := replace hg ht (full (R i)) hw
  have ht' := C.closed hr ⟨i,_,_,h,hf⟩
  let F := fun U : Routing tail head s b =>
    a ∈ (U i).arcs → routingLoad tail head d U a ≤ x a + D
  have h0 : F T := by
    intro hat
    obtain ⟨w,he,he'⟩ := h.common
    have hnil : w = [] := by simpa using he.symm
    rw [he',hnil,List.append_nil] at hat
    have h1 := h.change d a
    rw [if_pos hat] at h1
    split at h1 <;> linarith [hf _ hat,hd i,hm i]
  suffices h' : F P from h' ha
  apply C.invariant ht' h0 _ _ hp
  rintro U W _ hu ⟨j,l,q,hj,hq⟩ haw
  have h1 := hj.change d a
  by_cases h2 : a ∈ q
  · rw [if_pos h2] at h1
    split at h1 <;> linarith [hq _ h2,hd j,hm j]
  have h3 : a ∈ (U i).arcs := by
    by_cases he : i = j
    · subst j
      obtain ⟨w,hl,hr'⟩ := hj.common
      rw [hr',List.mem_append] at haw
      rw [hl]
      exact List.mem_append_right _ (haw.resolve_left h2)
    rwa [hj.other i he] at haw
  rw [if_neg h2] at h1
  split at h1 <;> linarith [hu h3,hd j]

theorem weak (hg : IsRankedDAG tail head) (ht : ∀ i, b i ≠ s)
    (hd : ∀ i, 0 < d i) (hx : FractionalMultiflow tail head s b d x)
    {D : ℝ} (hD : 0 ≤ D) (hm : ∀ i, d i ≤ D) :
    ∃ P : Routing tail head s b, ∀ a, routingLoad tail head d P a ≤ x a + D := by
  obtain ⟨R⟩ := initial hg ht hd hx
  obtain ⟨C⟩ := sink_exists (Up d x) R
  obtain ⟨P,hp⟩ := C.inhabited
  refine ⟨P,fun a => ?_⟩
  by_contra! h
  obtain ⟨i,hi⟩ := used d ((add_nonneg (hx.1 a) hD).trans_lt h)
  exact h.not_ge (covers C hg ht hd hx hm hp i a hi)

theorem e04_weak {n : ℕ} [NeZero n] {t : Fin n → V} {d : Fin n → ℝ}
    (hg : C1.Acyclic tail head) (hi : Function.Injective t) (ht : ∀ i, t i ≠ s)
    (hd : ∀ i, 0 < d i) (hx : C1.EquationOne tail head s t d x) :
    ∃ P : Routing tail head s t, ∀ a, routingLoad tail head d P a ≤ x a + C1.largest d :=
  weak ((C1.ranked_iff_acyclic _ _).mpr hg) ht hd ((C1.equationOne_iff hi ht).mp hx)
    ((hd 0).le.trans (Finset.le_sup' d (Finset.mem_univ 0)))
    (fun i => Finset.le_sup' d (Finset.mem_univ i))


end Up

end Msverify.OneSided

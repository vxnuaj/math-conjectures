/- E05. Only positive original support needs to be occupied eventually. -/
import Msverify.ExternalInputs.OneSided.Barrier

namespace Msverify.OneSided
open EstablishedBounds.Splice Relation

variable {V A I : Type*} {tail head : A → V} {s t v : V} {b : I → V}

variable [Fintype V] [Fintype A] [Fintype I] [DecidableEq V] [DecidableEq A]
  {d : I → ℝ} {x : A → ℝ} {a : A}

theorem support (hg : IsRankedDAG tail head) (ht : ∀ i, b i ≠ s)
    (hd : ∀ i, 0 < d i) (hx : FractionalMultiflow tail head s b d x)
    (ha : 0 < x a) :
    ∃ i, ∃ p : DirectedPath tail head s (b i), a ∈ p.arcs ∧ ∀ e ∈ p.arcs, 0 < x e := by
  obtain ⟨g,hg',hs⟩ := hx.exists_pathDecomposition tail head hg ht fun i => (hd i).le
  have hn (i e) : 0 ≤ g i e := (hg' i).flow_nonneg tail head e
  rw [← hs] at ha
  obtain ⟨i,_,hi⟩ := (Finset.sum_pos_iff_of_nonneg (fun i _ => hn i a)).mp ha
  obtain ⟨w,hw,_,he⟩ := hg' i
  have hp (p : DirectedPath tail head s (b i)) (e) : 0 ≤ w p * (p.flow e : ℝ) :=
    mul_nonneg (hw p) (by exact_mod_cast p.flow_nonneg e)
  rw [he] at hi
  obtain ⟨p,_,hpos⟩ := (Finset.sum_pos_iff_of_nonneg (fun p _ => hp p a)).mp hi
  have ham : a ∈ p.arcs := by
    by_contra hf
    rw [(p.flow_eq_zero_iff_not_mem _).mpr hf,Int.cast_zero,mul_zero] at hpos
    exact lt_irrefl _ hpos
  refine ⟨i,p,ham,fun e hem => ?_⟩
  rw [← hs]
  apply (Finset.sum_pos_iff_of_nonneg (fun i _ => hn i e)).mpr
  refine ⟨i,Finset.mem_univ _,?_⟩
  rw [he]
  apply (Finset.sum_pos_iff_of_nonneg (fun p _ => hp p e)).mpr
  refine ⟨p,Finset.mem_univ _,?_⟩
  rwa [(p.flow_eq_one_iff_mem _).mpr hem,← (p.flow_eq_one_iff_mem _).mpr ham]

namespace Down

variable (C : Sink (Down d x (tail := tail) (head := head) (s := s) (b := b)))
  {P Q : Routing tail head s b}

def Fixed (a : A) : Prop :=
  ∀ U ∈ C.members, ∀ i l v, Prefix (U i) v l →
    (∀ e ∈ l, x e ≤ routingLoad tail head d U e) → a ∉ l

omit [Fintype V] [Fintype A] [DecidableEq V] in
theorem rigid (hd : ∀ i, 0 < d i) (ha : Fixed C a)
    (hp : P ∈ C.members) (hq : Q ∈ C.members) :
    routingLoad tail head d P a = routingLoad tail head d Q a := by
  apply C.equal hp hq (fun R => routingLoad tail head d R a)
  rintro U Y hu ⟨j,l,r,hh,hf⟩
  obtain ⟨v,hl,_⟩ := hh.old
  have H := hh.change d a
  rw [if_neg (ha U hu j l v hl hf)] at H
  split at H <;> linarith [hd j]

omit [Fintype V] [Fintype A] [DecidableEq V] in
theorem frozen_path (ha : Fixed C a) (hp : P ∈ C.members) {i : I} (hi : a ∈ (P i).arcs)
    (Q) (hq : Q ∈ C.members) : a ∈ (Q i).arcs := by
  apply C.invariant hp (F := fun R => a ∈ (R i).arcs) hi _ Q hq
  rintro U Y hu hmem ⟨j,l,r,hh,hf⟩
  obtain ⟨v,hl,_⟩ := hh.old
  exact hh.kept _ hmem (ha U hu j l v hl hf)

theorem flexible (hg : IsRankedDAG tail head) (ht : ∀ i, b i ≠ s)
    (hd : ∀ i, 0 < d i) (hx : FractionalMultiflow tail head s b d x)
    (ha : 0 < x a) (hh : Inside C (head a)) : ¬Fixed C a := by
  intro hf
  obtain ⟨_,p,hp,_⟩ := support hg ht hd hx ha
  obtain ⟨u,_,_,_,hpre⟩ := (full p).split hp
  obtain ⟨U,hu,j,l,hl,hs⟩ := hh
  obtain ⟨Y,hy⟩ := replace hg ht hl hpre.1
  have hY := C.closed hu (show Down d x U Y from ⟨j,_,_,hy,hs⟩)
  have H := hy.change d a
  rw [if_neg (hf U hu j l _ hl hs),if_pos (by simp),rigid C hd hf hu hY] at H
  linarith [hd j]

theorem entry (hg : IsRankedDAG tail head) (ht : ∀ i, b i ≠ s)
    (hd : ∀ i, 0 < d i) (hx : FractionalMultiflow tail head s b d x)
    (hu : ¬Inside C (tail a)) (hv : Inside C (head a)) : x a = 0 := by
  refine le_antisymm (le_of_not_gt fun ha => flexible C hg ht hd hx ha hv ?_) (hx.1 _)
  intro U hU j l w hl hs hm
  obtain ⟨u,z,he,hpre,_⟩ := hl.split hm
  rw [he] at hs
  exact hu ⟨U,hU,j,_,hpre,fun e he' => hs e (List.mem_append_left _ he')⟩

theorem exit (hg : IsRankedDAG tail head) (ht : ∀ i, b i ≠ s)
    (hd : ∀ i, 0 < d i) (hp : P ∈ C.members)
    (hu : Inside C (tail a)) (hv : ¬Inside C (head a))
    (hy : 0 < routingLoad tail head d P a) : routingLoad tail head d P a < x a := by
  obtain ⟨ρ,hr⟩ := hg
  have ha : Fixed C a := fun U hU _ _ _ hl hf hm => hv ⟨U,hU,prefix_paid hl hf hm⟩
  obtain ⟨i,hi⟩ := used d hy
  have hmem := frozen_path C ha hp hi
  have hw (R) (hR : R ∈ C.members) : ∃ u, Prefix (R i) (tail a) u := by
    obtain ⟨u,_,_,hu',_⟩ := (full (R i)).split (hmem _ hR)
    exact ⟨u,hu'⟩
  obtain ⟨Q,hq,l,hl,hf⟩ := pay C ρ i (tail a) hr ht hd hw hu
  obtain ⟨u,_,_,h1,h2⟩ := (full (Q i)).split (hmem Q hq)
  by_contra! hn
  apply hv
  refine ⟨Q,hq,i,_,h2,fun e he => ?_⟩
  simp at he
  rcases he with he|rfl
  · exact hf e (hl.at_rank hr (h1.sub he) ((ranks hr h1.1).2 _ he).2)
  rwa [← rigid C hd ha hp hq]

theorem positive_step (hg : IsRankedDAG tail head) (ht : ∀ i, b i ≠ s)
    (hd : ∀ i, 0 < d i) (hx : FractionalMultiflow tail head s b d x)
    (hu : Inside C (tail a)) (ha : 0 < x a) : Inside C (head a) := by
  classical
  by_contra hv
  let S := Finset.univ.filter (Inside C)
  have hs (z) : z ∈ S ↔ Inside C z := by simp [S]
  obtain ⟨P,hp⟩ := C.inhabited
  have hn := routingLoad_nonneg tail head (fun i => (hd i).le) P
  have h1 : (∑ e ∈ outCut tail head S, routingLoad tail head d P e) <
      ∑ e ∈ outCut tail head S, x e := by
    apply Finset.sum_lt_sum
    · intro e he
      obtain ⟨_,he1,he2⟩ := Finset.mem_filter.mp he
      rcases (hn e).eq_or_lt with hz|hy
      · exact hz ▸ hx.1 e
      exact (exit C hg ht hd hp ((hs _).mp he1) (mt (hs _).mpr he2) hy).le
    refine ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hs _).mpr hu,mt (hs _).mp hv⟩,?_⟩
    rcases (hn a).eq_or_lt with hz|hy
    · exact hz ▸ ha
    exact exit C hg ht hd hp hu hv hy
  have h2 : (∑ e ∈ inCut tail head S, x e) ≤
      ∑ e ∈ inCut tail head S, routingLoad tail head d P e := by
    apply Finset.sum_le_sum
    intro e he
    obtain ⟨_,he1,he2⟩ := Finset.mem_filter.mp he
    rw [entry C hg ht hd hx (mt (hs _).mpr he1) ((hs _).mp he2)]
    exact hn _
  linarith [cut hx P S]

theorem accessible (hg : IsRankedDAG tail head) (ht : ∀ i, b i ≠ s)
    (hd : ∀ i, 0 < d i) (hx : FractionalMultiflow tail head s b d x)
    (ha : 0 < x a) : Inside C (head a) := by
  obtain ⟨i,p,hp,hs⟩ := support hg ht hd hx ha
  obtain ⟨u,_,_,_,hl⟩ := (full p).split hp
  obtain ⟨R,hr⟩ := C.inhabited
  have h (l) (w z : V) (hw : ArcWalk tail head w z l)
      (hpos : ∀ e ∈ l, 0 < x e) (h0 : Inside C w) : Inside C z := by
    induction l generalizing w with
    | nil => exact (show w = z from hw) ▸ h0
    | cons e l ih =>
      apply ih _ hw.2 (fun j hj => hpos _ (List.mem_cons_of_mem _ hj))
      exact positive_step C hg ht hd hx ((show tail e = w from hw.1) ▸ h0)
        (hpos e (List.mem_cons_self ..))
  exact h _ _ _ hl.1 (fun e he => hs e (hl.sub he))
    ⟨R,hr,i,[],⟨rfl,(R i).arcs,rfl⟩,by simp⟩

theorem lower (hg : IsRankedDAG tail head) (ht : ∀ i, b i ≠ s)
    (hd : ∀ i, 0 < d i) (hx : FractionalMultiflow tail head s b d x)
    {D : ℝ} (hD : 0 ≤ D) (hm : ∀ i, d i ≤ D)
    (hp : P ∈ C.members) (a : A) :
    x a - D ≤ routingLoad tail head d P a := by
  by_cases ha : 0 < x a
  · have hn := flexible C hg ht hd hx ha (accessible C hg ht hd hx ha)
    unfold Fixed at hn
    push Not at hn
    obtain ⟨Q,hq,i,l,v,_,hf,hl⟩ := hn
    have h0 : x a - D ≤ routingLoad tail head d Q a := by linarith [hf a hl]
    apply C.invariant hq (F := fun Y => x a - D ≤ routingLoad tail head d Y a) h0 _ P hp
    rintro U Y _ h ⟨j,u,r,hj,hu⟩
    have H := hj.change d a
    by_cases h1 : a ∈ u
    · rw [if_pos h1] at H
      split at H <;> linarith [hu a h1,hm j]
    rw [if_neg h1] at H
    split at H <;> linarith [hd j]
  exact (sub_nonpos.mpr ((le_of_not_gt ha).trans hD)).trans
    (routingLoad_nonneg _ _ (fun i => (hd i).le) P a)

theorem e05 {n : ℕ} [NeZero n] {t : Fin n → V} {d : Fin n → ℝ}
    (hg : C1.Acyclic tail head) (hi : Function.Injective t) (ht : ∀ i, t i ≠ s)
    (hd : ∀ i, 0 < d i) (hx : C1.EquationOne tail head s t d x) :
    ∃ P : Routing tail head s t, ∀ a, x a - C1.largest d ≤ routingLoad tail head d P a := by
  have hf := (C1.equationOne_iff hi ht).mp hx
  have hr := (C1.ranked_iff_acyclic _ _).mpr hg
  obtain ⟨R⟩ := initial hr ht hd hf
  obtain ⟨C⟩ := sink_exists (Down d x) R
  obtain ⟨P,hp⟩ := C.inhabited
  exact ⟨P,lower C hr ht hd hf ((hd 0).le.trans (Finset.le_sup' d (Finset.mem_univ 0)))
    (fun i => Finset.le_sup' d (Finset.mem_univ i)) hp⟩


end Down

end Msverify.OneSided

/- Prefix substitutions on a common DAG. -/
import Msverify.EstablishedBounds.SpliceEquivalence
import Msverify.EstablishedBounds.Aggregate

namespace Msverify.OneSided
open EstablishedBounds.Splice Relation

variable {V A I : Type*} {tail head : A → V} {s t v : V} {b : I → V}

structure Sink {R : Type*} (step : R → R → Prop) where
  members : Finset R
  inhabited : members.Nonempty
  closed : ∀ {p q}, p ∈ members → step p q → q ∈ members
  connected : ∀ {p q}, p ∈ members → q ∈ members → ReflTransGen step p q

theorem sink_exists {R : Type*} [Finite R] (step : R → R → Prop) (p : R) :
    Nonempty (Sink step) := by
  classical
  letI := Fintype.ofFinite R
  let S := fun x => Finset.univ.filter (ReflTransGen step x)
  have hm {x y} : y ∈ S x ↔ ReflTransGen step x y := by simp [S]
  obtain ⟨q,_,h⟩ := Finset.exists_min_image Finset.univ (fun x => (S x).card) ⟨p,by simp⟩
  refine ⟨⟨S q,⟨q,hm.mpr .refl⟩,fun hp hstep => hm.mpr ((hm.mp hp).tail hstep),?_⟩⟩
  intro x y hx hy
  have hs : S x ⊆ S q := fun z hz => hm.mpr ((hm.mp hx).trans (hm.mp hz))
  exact hm.mp (by rwa [Finset.eq_of_subset_of_card_le hs (h x (Finset.mem_univ _))])

theorem Sink.invariant {R : Type*} {step : R → R → Prop} (C : Sink step)
    {p : R} (hp : p ∈ C.members) {F : R → Prop} (h : F p)
    (hs : ∀ P Q, P ∈ C.members → F P → step P Q → F Q)
    (q : R) (hq : q ∈ C.members) : F q := by
  have aux : ∀ r, ReflTransGen step p r → r ∈ C.members ∧ F r := by
    intro r hr
    induction hr with
    | refl => exact ⟨hp,h⟩
    | tail _ ht ih => exact ⟨C.closed ih.1 ht,hs _ _ ih.1 ih.2 ht⟩
  exact (aux _ (C.connected hp hq)).2

theorem Sink.equal {R : Type*} {step : R → R → Prop} (C : Sink step)
    {p q : R} (hp : p ∈ C.members) (hq : q ∈ C.members) (f : R → ℝ)
    (hs : ∀ P Q, P ∈ C.members → step P Q → f P ≤ f Q) : f p = f q := by
  have h {u w} (hu : u ∈ C.members) (hw : w ∈ C.members) : f u ≤ f w :=
    C.invariant hu (F := fun r => f u ≤ f r) le_rfl
      (fun _ _ h1 h2 h3 => h2.trans (hs _ _ h1 h3)) w hw
  exact le_antisymm (h hp hq) (h hq hp)

def Prefix (p : DirectedPath tail head s t) (v : V) (l : List A) : Prop :=
  ArcWalk tail head s v l ∧ ∃ r, p.arcs = l ++ r

theorem full (p : DirectedPath tail head s t) : Prefix p t p.arcs :=
  ⟨directedPath_to_arcWalk _ _ p,[],by simp⟩

theorem Prefix.sub {p : DirectedPath tail head s t} {l : List A}
    (h : Prefix p v l) {a} (ha : a ∈ l) : a ∈ p.arcs := by
  obtain ⟨r,hr⟩ := h.2
  rw [hr]
  exact List.mem_append_left _ ha

theorem split_arc {l : List A} (h : ArcWalk tail head s t l) {a : A} (ha : a ∈ l) :
    ∃ u w, l = u ++ a :: w ∧ ArcWalk tail head s (tail a) u ∧
      ArcWalk tail head s (head a) (u ++ [a]) ∧ ArcWalk tail head (head a) t w := by
  obtain ⟨u,w,rfl⟩ := List.append_of_mem ha
  obtain ⟨z,hz,hw⟩ := arcWalk_split _ _ _ _ h
  have he : tail a = z := hw.1
  subst z
  exact ⟨u,w,rfl,hz,arcWalk_append _ _ hz (show ArcWalk tail head (tail a) (head a) [a] from
    ⟨rfl,rfl⟩),hw.2⟩

theorem Prefix.split {p : DirectedPath tail head s t} {l : List A}
    (h : Prefix p v l) {a} (ha : a ∈ l) :
    ∃ u w, l = u ++ a :: w ∧ Prefix p (tail a) u ∧ Prefix p (head a) (u ++ [a]) := by
  obtain ⟨u,w,he,ht,hh,_⟩ := split_arc h.1 ha
  obtain ⟨r,hr⟩ := h.2
  refine ⟨u,w,he,⟨ht,a :: (w ++ r),?_⟩,⟨hh,w ++ r,?_⟩⟩ <;> simp [hr,he]

structure Replace (P Q : Routing tail head s b) (i : I) (l r : List A) : Prop where
  old : ∃ v, Prefix (P i) v l ∧ ArcWalk tail head s v r
  common : ∃ w, (P i).arcs = l ++ w ∧ (Q i).arcs = r ++ w
  other : ∀ j, j ≠ i → Q j = P j

theorem replace {P : Routing tail head s b} {i : I} {l r : List A}
    (hg : IsRankedDAG tail head) (ht : ∀ j, b j ≠ s) (hl : Prefix (P i) v l)
    (hr : ArcWalk tail head s v r) : ∃ Q, Replace P Q i l r := by
  classical
  obtain ⟨rank,hg⟩ := hg
  obtain ⟨w,he⟩ := hl.2
  have hw := directedPath_to_arcWalk _ _ (P i)
  rw [he] at hw
  obtain ⟨z,hz,hw⟩ := arcWalk_split _ _ l w hw
  have hv : z = v := by
    by_cases h0 : l = []
    · subst l
      exact (show s = z from hz).symm.trans hl.1
    exact (arcWalk_end _ _ h0 hz).symm.trans (arcWalk_end _ _ h0 hl.1)
  subst z
  have hnew := arcWalk_append _ _ hr hw
  have hn : r ++ w ≠ [] := by
    intro he'
    rw [he'] at hnew
    exact ht i (show s = b i from hnew).symm
  let Q := Function.update P i (directedPathOfArcWalk _ _ rank hg _ hn hnew)
  exact ⟨Q,⟨v,hl,hr⟩,⟨w,he,by simp [Q]⟩,fun j hj => Function.update_of_ne hj _ _⟩

variable [Fintype I] [DecidableEq A] {P Q : Routing tail head s b} {i : I}
  {l r : List A} {a : A}

theorem Replace.change (h : Replace P Q i l r) (d : I → ℝ) (a : A) :
    routingLoad tail head d Q a - routingLoad tail head d P a =
      (if a ∈ r then d i else 0) - (if a ∈ l then d i else 0) := by
  classical
  have aux (R : Routing tail head s b) (w : List A) (hw : (R i).arcs = w) :
      d i * ((R i).flow a : ℝ) = if a ∈ w then d i else 0 := by
    rw [DirectedPath.flow,arcListFlow_eq_indicator (R i).arc_nodup,hw]
    split <;> simp_all only [Int.cast_one,Int.cast_zero,mul_one,mul_zero]
  obtain ⟨w,hp,hq⟩ := h.common
  unfold routingLoad
  rw [← Finset.sum_sub_distrib,Finset.sum_eq_single i]
  · rw [aux _ _ hq,aux _ _ hp]
    have hp' := (P i).arc_nodup
    have hq' := (Q i).arc_nodup
    rw [hp] at hp'
    rw [hq] at hq'
    by_cases hw : a ∈ w
    · have hl : a ∉ l := fun ha => List.disjoint_of_nodup_append hp' ha hw
      have hr : a ∉ r := fun ha => List.disjoint_of_nodup_append hq' ha hw
      simp [hl,hr,hw]
    simp [hw]
  · intro j _ hji
    rw [h.other j hji,sub_self]
  · simp

omit [Fintype I] [DecidableEq A] in
theorem Replace.kept (h : Replace P Q i l r) (j : I)
    (hp : a ∈ (P j).arcs) (hn : a ∉ l) : a ∈ (Q j).arcs := by
  by_cases he : j = i
  · subst j
    obtain ⟨w,hl,hr⟩ := h.common
    rw [hl,List.mem_append] at hp
    rw [hr]
    exact List.mem_append_right _ (hp.resolve_left hn)
  rwa [h.other j he]

variable [Fintype V] [Fintype A] [DecidableEq V]
  {d : I → ℝ} {x : A → ℝ}

theorem initial (hg : IsRankedDAG tail head) (ht : ∀ i, b i ≠ s)
    (hd : ∀ i, 0 < d i) (hx : FractionalMultiflow tail head s b d x) :
    Nonempty (Routing tail head s b) := by
  obtain ⟨g,hg',_⟩ := hx.exists_pathDecomposition tail head hg ht fun i => (hd i).le
  have H (i) : Nonempty (DirectedPath tail head s (b i)) := by
    obtain ⟨p,hp,h1,_⟩ := hg' i
    obtain ⟨r,_,_⟩ := (Finset.sum_pos_iff_of_nonneg (fun i _ => hp i)).mp (h1.symm ▸ hd i)
    exact ⟨r⟩
  exact ⟨fun i => Classical.choice (H i)⟩

omit [Fintype V] [Fintype A] [DecidableEq V] in
theorem used (d : I → ℝ) (h : 0 < routingLoad tail head d P a) :
    ∃ i, a ∈ (P i).arcs := by
  by_contra! hf
  have h0 : routingLoad tail head d P a = 0 := Finset.sum_eq_zero fun i _ => by
    rw [((P i).flow_eq_zero_iff_not_mem _).mpr (hf i),Int.cast_zero,mul_zero]
  exact h.ne' h0

omit [Fintype V] in
theorem cut (hx : FractionalMultiflow tail head s b d x)
    (P : Routing tail head s b) (S : Finset V) :
    (∑ a ∈ outCut tail head S, routingLoad tail head d P a) -
    (∑ a ∈ inCut tail head S, routingLoad tail head d P a) =
    (∑ a ∈ outCut tail head S, x a) - (∑ a ∈ inCut tail head S, x a) := by
  rw [← crossing_identity,← crossing_identity]
  exact Finset.sum_congr rfl fun v _ => (div_routingLoad _ _ _ _ _).trans (hx.2 v).symm


end Msverify.OneSided

/- A compulsory event in the complement of a large point has
more slots than the possible mass of sinks plus inactive slots. -/
import Msverify.K3.Independent.RankArrowsSmall

namespace Msverify.K3.RankArrows

open Finset

variable {ι : Type*} {D b : ℕ} {R : ι → ι → Prop}
  {S J W : Finset ι} {x y z : ι}

theorem Step.middle_intersect (hm : D < J.card)
    (P Q : ι → Prop) (p : Shut (Step D b J R) P) (q : Shut (Step D b J R) Q)
    (dis : ∀ i, P i → Q i → False) (px : P x) (e : Step D b J R x y)
    (qz : Q z) (incident : ∃ j ∈ J, Adj (Step D b J R) j z ∨ z ∈ J) :
    False := by
  obtain ⟨u,hu,pu⟩ : ∃ u ∈ J, P u := by
    rcases e.2.1 hm with h|h
    · exact ⟨x,h,px⟩
    exact ⟨y,h,p px e⟩
  obtain ⟨v,hv,qv⟩ : ∃ v ∈ J, Q v := by
    by_cases hz : z ∈ J
    · exact ⟨z,hz,qz⟩
    obtain ⟨j,hj,h⟩ := incident
    rcases h.resolve_right hz with a|a
    · exact (dis _ (p pu ((Step.from hu hz).mpr ((Step.from hj hz).mp a))) qz).elim
    exact ⟨j,hj,q qz a⟩
  by_cases hx : x ∈ J
  · by_cases hy : y ∈ J
    · exact dis v (p pu (e.all_inside hx hy hu hv (fun t => dis v (t ▸ pu) qv))) qv
    exact dis y (p px e) (q qv ((Step.from hv hy).mpr ((Step.from hx hy).mp e)))
  have hy := (e.2.1 hm).resolve_left hx
  exact dis v (p px ((Step.into hx hv).mpr ((Step.into hx hy).mp e))) qv

variable [DecidableEq ι]

/-- Surviving exterior vertices are precisely those adjacent to some
old event vertex. -/
noncomputable def outer (J S : Finset ι) (R : ι → ι → Prop) : Finset ι := by
  classical
  exact (S \ J).filter fun y => ∃ i ∈ J, Adj R i y

theorem mem_outer :
    y ∈ outer J S R ↔ (y ∈ S ∧ y ∉ J) ∧ ∃ i ∈ J, Adj R i y := by
  classical
  simp [outer]

theorem outer_link (hx : x ∈ J) (hy : y ∈ outer J S R) :
    Adj (Step D b J R) x y :=
  (Step.across hx (mem_outer.mp hy).1.2).mpr (mem_outer.mp hy).2

theorem outer_incident (hz : z ∈ J ∪ outer J S R) (nonempty : J.Nonempty) :
    ∃ j ∈ J, Adj (Step D b J R) j z ∨ z ∈ J := by
  obtain ⟨j,hj⟩ := nonempty
  exact ⟨j,hj,(mem_union.mp hz).symm.imp (outer_link hj) id⟩

theorem outer_degree (g : Good D b S R) (hx : x ∈ J) (sx : x ∈ S)
    (no : ¬ ∃ i ∈ J, ∃ j ∈ J, R i j) : b ≤ (outer J S R).card := by
  obtain ⟨T,bt,ht⟩ := g.degree sx
  refine bt.trans (card_le_card ?_)
  intro y hy
  have edge := ht y hy
  have ny : y ∉ J := fun hj => no (edge.elim
    (fun e => ⟨x,hx,y,hj,e⟩) (fun e => ⟨y,hj,x,hx,e⟩))
  exact mem_outer.mpr ⟨⟨(g.incident edge).2.1,ny⟩,x,hx,edge⟩

theorem outer_large (g : Good D b S R) (hm : D < J.card)
    (hx : x ∈ J) (sx : x ∈ S) : D + b ≤ (J ∪ outer J S R).card := by
  by_cases inside : ∃ i ∈ J, ∃ j ∈ J, R i j
  · refine g.large.trans (card_le_card ?_)
    intro y sy
    by_cases hy : y ∈ J
    · exact mem_union.mpr (Or.inl hy)
    have neighbor := Step.star g inside hx hy sy
    exact mem_union.mpr (Or.inr (mem_outer.mpr
      ⟨⟨sy,hy⟩,(Step.across hx hy).mp neighbor⟩))
  have dis : Disjoint J (outer J S R) :=
    disjoint_left.mpr fun _ hy py => (mem_outer.mp py).1.2 hy
  rw [card_union_of_disjoint dis]
  exact Nat.add_le_add hm.le (outer_degree g hx sx inside)

theorem Step.middle_ends (g : Good D b S R) (hm : D < J.card)
    (e : Step D b J R x y) :
    x ∈ J ∪ outer J S R ∧ y ∈ J ∪ outer J S R ∧ x ≠ y := by
  have f (i j : ι) (a : Adj (Step D b J R) i j) (si : i ∈ S ∪ J)
      (touch : i ∈ J ∨ j ∈ J) : i ∈ J ∪ outer J S R := by
    by_cases ni : i ∈ J
    · exact mem_union.mpr (Or.inl ni)
    exact mem_union.mpr (Or.inr (mem_outer.mpr
      ⟨⟨(mem_union.mp si).resolve_right ni,ni⟩,
       (Step.across (touch.resolve_left ni) ni).mp a.symm⟩))
  obtain ⟨sx,sy,ne⟩ := Step.ends g e
  exact ⟨f _ _ (Or.inl e) sx (e.2.1 hm),f _ _ (Or.inr e) sy (e.2.1 hm).symm,ne⟩

theorem Step.middle_pair (hm : D < J.card) (e : Step D b J R x y)
    (sx : x ∈ J ∪ outer J S R) (sy : y ∈ J ∪ outer J S R)
    (sz : z ∈ J ∪ outer J S R) :
    Adj (Step D b J R) z x ∨ Adj (Step D b J R) z y := by
  by_cases iz : z ∈ J
  · by_cases ix : x ∈ J
    · by_cases iy : y ∈ J
      · by_cases t : z = x
        · subst z; exact Or.inr (Or.inl e)
        exact Or.inl (Or.inl (e.all_inside ix iy iz ix t))
      exact Or.inr (outer_link iz ((mem_union.mp sy).resolve_left iy))
    exact Or.inl (outer_link iz ((mem_union.mp sx).resolve_left ix))
  have oz := (mem_union.mp sz).resolve_left iz
  exact (e.2.1 hm).imp (fun ix => Adj.symm (outer_link ix oz))
    (fun iy => Adj.symm (outer_link iy oz))

theorem Step.middle_degree (g : Good D b S R) (hb : b ≤ D) (hm : D < J.card)
    (hi : ∃ i ∈ J, i ∈ S) (sx : x ∈ J ∪ outer J S R) :
    ∃ T : Finset ι, b ≤ T.card ∧ ∀ y ∈ T, Adj (Step D b J R) x y := by
  obtain ⟨i,ij,si⟩ := hi
  rcases mem_union.mp sx with ix|ox
  · by_cases inside : ∃ i ∈ J, ∃ j ∈ J, R i j
    · refine ⟨J.erase x,?_,fun y hy => ?_⟩
      · rw [card_erase_of_mem ix]; omega
      obtain ⟨ne,yj⟩ := mem_erase.mp hy
      exact Or.inl ((Step.inside ix yj).mpr ⟨ne.symm,hb.trans hm.le,inside⟩)
    exact ⟨_,outer_degree g ij si inside,fun _ => outer_link ix⟩
  exact ⟨J,hb.trans hm.le,fun y hy => Adj.symm (outer_link hy ox)⟩

theorem Good.middle (g : Good D b S R) (hb : b ≤ D) (hm : D < J.card)
    (room : (S ∪ J).card < 2 * D) :
    Good D b (J ∪ outer J S R) (Step D b J R) := by
  obtain ⟨T,dt,ht⟩ := g.lights
  obtain ⟨i,ij,it⟩ : ∃ i ∈ J, i ∈ T := by
    by_contra! no
    have sub : T ⊆ S := by
      intro t a
      obtain ⟨w,e⟩ := ht _ a
      exact (g.ends e).1
    have card := card_le_card (union_subset_union sub (Subset.refl J))
    rw [card_union_of_disjoint (disjoint_left.mpr (fun i ti ji => no i ji ti))] at card
    omega
  obtain ⟨w,e⟩ := ht i it
  have si := (g.ends e).1
  have newedge : Step D b J R i w :=
    ⟨(g.ends e).2.2,fun _ => Or.inl ij,fun _ _ => hb.trans hm.le,
     _,_,e,Or.inl rfl,Or.inl rfl⟩
  refine ⟨fun {_ _} a => Step.middle_ends g hm a,outer_large g hm ij si,
    fun {_ _ _} a sz => Step.middle_pair hm a (Step.middle_ends g hm a).1
      (Step.middle_ends g hm a).2.1 sz,fun {_} sx => Step.middle_degree g hb hm ⟨i,ij,si⟩ sx,
    ⟨J,hm.le,fun _ hj => newedge.lift_light ij hj⟩,?_⟩
  intro P Q p q dis x y z px a sz qz
  exact Step.middle_intersect hm P Q p q dis px a qz (outer_incident sz ⟨i,ij⟩)

end Msverify.K3.RankArrows

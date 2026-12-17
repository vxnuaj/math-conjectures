/- A small event deletes no arrow with an exterior endpoint.
   If a small event deletes the last outgoing arrows of some active
   slots, its previously active part was closed under outgoing arrows. -/
import Msverify.K3.Independent.RankArrowsDefs

namespace Msverify.K3.RankArrows

open Finset

variable {ι : Type*} {D b : ℕ} {R : ι → ι → Prop} {S J : Finset ι}
  {x y z : ι}

theorem Step.outside_old (hs : J.card ≤ D) (g : Good D b S R) (nx : x ∉ J)
    (e : R x y) : Step D b J R x y :=
  ⟨(g.ends e).2.2,fun ht => (hs.not_gt ht).elim,fun p => (nx p).elim,
    _,_,e,Or.inl rfl,Or.inl rfl⟩

theorem Step.adj_out (hs : J.card ≤ D) (g : Good D b S R) (nx : x ∉ J)
    (e : Adj R x y) : Adj (Step D b J R) x y := by
  by_cases hy : y ∈ J
  · exact Adj.symm ((Step.across hy nx).mpr ⟨_,hy,e.symm⟩)
  exact (Step.other nx hy hs g).mpr e

theorem Step.star (g : Good D b S R) (e : ∃ i ∈ J, ∃ j ∈ J, R i j)
    (hx : x ∈ J) (hy : y ∉ J) (sy : y ∈ S) : Adj (Step D b J R) x y := by
  obtain ⟨i,hi,j,hj,o⟩ := e
  rw [Step.across hx hy]
  rcases g.pair o sy with a|a
  · exact ⟨i,hi,a.symm⟩
  exact ⟨j,hj,a.symm⟩

/-- The only way to have an interior arrow is to have all of them. -/
theorem Step.all_inside (e : Step D b J R x y) (hx : x ∈ J) (hy : y ∈ J)
    {v w : ι} (hv : v ∈ J) (hw : w ∈ J) (ne : v ≠ w) :
    Step D b J R v w :=
  (Step.inside hv hw).mpr ⟨ne,((Step.inside hx hy).mp e).2⟩

theorem Step.lift_light
    (e : Step D b J R x y) (hx : x ∈ J) (hz : z ∈ J) :
    ∃ w, Step D b J R z w := by
  by_cases hy : y ∈ J
  · by_cases h : z = x
    · exact ⟨_,h.symm ▸ e⟩
    exact ⟨_,e.all_inside hx hy hz hx h⟩
  exact ⟨y,(Step.from hz hy).mpr ((Step.from hx hy).mp e)⟩

variable [DecidableEq ι]

theorem Step.small_pair (g : Good D b S R) (hs : J.card ≤ D)
    (hit : ∃ i ∈ J, i ∈ S) (e : Step D b J R x y) (hz : z ∈ S ∪ J) :
    Adj (Step D b J R) z x ∨ Adj (Step D b J R) z y := by
  by_cases nz : z ∈ J
  · by_cases hx : x ∈ J
    · by_cases hy : y ∈ J
      · by_cases h : z = x
        · subst z; exact Or.inr (Or.inl e)
        exact Or.inl (Or.inl (e.all_inside hx hy nz hx h))
      exact Or.inr (Or.inl ((Step.from nz hy).mpr ((Step.from hx hy).mp e)))
    by_cases hy : y ∈ J
    · exact Or.inl (Or.inr ((Step.into hx nz).mpr ((Step.into hx hy).mp e)))
    obtain ⟨i,hi,si⟩ := hit
    rcases g.pair ((Step.out hs hx hy).mp e).1 si with a|a
    · exact Or.inl ((Step.across nz hx).mpr ⟨i,hi,a⟩)
    exact Or.inr ((Step.across nz hy).mpr ⟨i,hi,a⟩)
  have sz := (mem_union.mp hz).resolve_right nz
  obtain ⟨_,_,_,i,j,o,u,v⟩ := e
  have transfer (w k : ι) (move : Forward.Exchange J w k) (a : Adj R z k) :
      Adj (Step D b J R) z w := by
    rcases move with rfl|⟨p,q⟩
    · exact Step.adj_out hs g nz a
    exact Adj.symm ((Step.across p nz).mpr ⟨_,q,a.symm⟩)
  exact (g.pair o sz).imp (transfer _ _ u) (transfer _ _ v)

theorem card_exterior (g : Good D b S R) (hs : J.card ≤ D) : b ≤ (S \ J).card := by
  have h := g.large
  have c := card_le_card (show S ⊆ (S \ J) ∪ J by grind)
  have u := card_union_le (S \ J) J
  omega

theorem Step.small_degree (g : Good D b S R) (hs : J.card ≤ D)
    (hit : ∃ i ∈ J, i ∈ S) (hx : x ∈ S ∪ J) :
    ∃ T : Finset ι, b ≤ T.card ∧ ∀ y ∈ T, Adj (Step D b J R) x y := by
  by_cases nx : x ∈ J
  · by_cases inside : ∃ i ∈ J, ∃ j ∈ J, R i j
    · exact ⟨S \ J,card_exterior g hs,fun y hy =>
        Step.star g inside nx (mem_sdiff.mp hy).2 (mem_sdiff.mp hy).1⟩
    obtain ⟨i,hi,si⟩ := hit
    obtain ⟨T,bT,ht⟩ := g.degree si
    refine ⟨T,bT,fun y hy => ?_⟩
    have edge := ht y hy
    have ny : y ∉ J := fun ty => inside (edge.elim
      (fun a => ⟨i,hi,y,ty,a⟩) (fun a => ⟨y,ty,i,hi,a⟩))
    exact (Step.across nx ny).mpr ⟨i,hi,edge⟩
  obtain ⟨T,bT,ht⟩ := g.degree ((mem_union.mp hx).resolve_right nx)
  exact ⟨T,bT,fun y hy => Step.adj_out hs g nx (ht y hy)⟩

theorem Step.small_lights (g : Good D b S R) (hs : J.card ≤ D) :
    ∃ T : Finset ι, D ≤ T.card ∧ ∀ x ∈ T, ∃ y, Step D b J R x y := by
  obtain ⟨T,dT,ht⟩ := g.lights
  by_cases keep : ∀ x ∈ T, x ∈ J → ∃ y, Step D b J R x y
  · refine ⟨T,dT,fun x hx => ?_⟩
    by_cases ix : x ∈ J
    · exact keep x hx ix
    obtain ⟨y,e⟩ := ht x hx
    exact ⟨_,Step.outside_old hs g ix e⟩
  push Not at keep
  obtain ⟨x,xt,xj,none⟩ := keep
  have no_out (i) (hi : i ∈ J) (j) (e : R i j) : j ∈ J := by
    by_contra nj
    exact none j ((Step.from xj nj).mpr ⟨i,hi,e⟩)
  obtain ⟨y,e⟩ := ht _ xt
  have yj := no_out x xj y e
  have tiny : J.card < b := by
    by_contra! nottiny
    exact none y ((Step.inside xj yj).mpr ⟨(g.ends e).2.2,nottiny,_,xj,_,yj,e⟩)
  refine ⟨S \ J,?_,fun z hz => ?_⟩
  · have c := card_le_card (show S ⊆ (S \ J) ∪ J by grind)
    have u := card_union_le (S \ J) J
    have h := g.large
    omega
  obtain ⟨sz,nz⟩ := mem_sdiff.mp hz
  obtain ⟨w,f⟩ := g.light_of_closed (P := (· ∈ J)) (fun i j hi => no_out i hi j) xj e sz nz
  exact ⟨_,Step.outside_old hs g nz f⟩


/-- The preimage of a closed set includes every old event slot
if any one new event slot belongs to the set. -/
def Pre (J : Finset ι) (P : ι → Prop) (i : ι) : Prop :=
  ∃ x, P x ∧ Forward.Exchange J x i

omit [DecidableEq ι] in
theorem Pre.shut (g : Good D b S R) (hs : J.card ≤ D)
    {P : ι → Prop} (sh : Shut (Step D b J R) P) : Shut R (Pre J P) := by
  rintro i j ⟨x,hx,m⟩ e
  by_cases hi : i ∈ J
  · have xj : x ∈ J := m.elim (fun t => t.symm ▸ hi) And.left
    by_cases hj : j ∈ J
    · exact ⟨x,hx,Or.inr ⟨xj,hj⟩⟩
    exact ⟨j,sh hx ((Step.from xj hj).mpr ⟨i,hi,e⟩),Or.inl rfl⟩
  obtain rfl := m.resolve_right (hi ∘ And.right)
  exact ⟨j,sh hx (Step.outside_old hs g hi e),Or.inl rfl⟩

omit [DecidableEq ι] in
theorem Pre.separate {P Q : ι → Prop} (dis : ∀ x, P x → Q x → False)
    (only : ¬((∃ u ∈ J, P u) ∧ (∃ v ∈ J, Q v))) :
    ∀ i, Pre J P i → Pre J Q i → False := by
  rintro i ⟨x,px,m⟩ ⟨y,qy,n⟩
  by_cases hi : i ∈ J
  · exact only ⟨⟨x,m.elim (fun t => t.symm ▸ hi) And.left,px⟩,
      ⟨y,n.elim (fun t => t.symm ▸ hi) And.left,qy⟩⟩
  rw [m.resolve_right (hi ∘ And.right)] at px
  rw [n.resolve_right (hi ∘ And.right)] at qy
  exact dis _ px qy

/- If two disjoint closed sets both meet the event, the event has
no outgoing arrow and neither exterior portion can point into it. -/
omit [DecidableEq ι] in
theorem Step.both (g : Good D b S R) (hs : J.card ≤ D)
    (hit : ∃ i ∈ J, i ∈ S)
    {P Q : ι → Prop} (p : Shut (Step D b J R) P) (q : Shut (Step D b J R) Q)
    (dis : ∀ i, P i → Q i → False) (hp : ∃ u ∈ J, P u) (hq : ∃ v ∈ J, Q v)
    (px : P x) (e : Step D b J R x y) : False := by
  obtain ⟨u,hu,pu⟩ := hp
  obtain ⟨v,hv,qv⟩ := hq
  have shut : Shut R (· ∈ J) := by
    intro i j hi old
    by_contra nj
    exact dis _ (p pu ((Step.from hu nj).mpr ⟨i,hi,old⟩))
      (q qv ((Step.from hv nj).mpr ⟨i,hi,old⟩))
  have exterior : Shut R (fun i => P i ∧ i ∉ J) := by
    rintro i j ⟨pi,ni⟩ old
    exact ⟨p pi (Step.outside_old hs g ni old),
      fun hj => dis v (p pi ((Step.into ni hv).mpr ⟨j,hj,old⟩)) qv⟩
  by_cases hx : x ∈ J
  · by_cases hy : y ∈ J
    · exact dis v (p pu (e.all_inside hx hy hu hv (fun t => dis v (t ▸ pu) qv))) qv
    obtain ⟨i,hi,old⟩ := (Step.from hx hy).mp e
    exact hy (shut hi old)
  by_cases hy : y ∈ J
  · exact dis v (p px ((Step.into hx hv).mpr ((Step.into hx hy).mp e))) qv
  obtain ⟨i,hi,si⟩ := hit
  exact g.intersect _ _ exterior shut (fun _ t => t.2) ⟨px,hx⟩
    ((Step.out hs hx hy).mp e).1 si hi

theorem Step.small_intersect (g : Good D b S R) (hs : J.card ≤ D)
    (hit : ∃ i ∈ J, i ∈ S)
    (P Q : ι → Prop) (p : Shut (Step D b J R) P) (q : Shut (Step D b J R) Q)
    (dis : ∀ i, P i → Q i → False)
    (px : P x) (e : Step D b J R x y) (sz : z ∈ S ∪ J) (qz : Q z) : False := by
  by_cases both : (∃ u ∈ J, P u) ∧ (∃ v ∈ J, Q v)
  · exact e.both g hs hit p q dis both.1 both.2 px
  obtain ⟨_,_,_,i,j,old,m,_⟩ := e
  have oldq : ∃ k ∈ S, Pre J Q k := by
    rcases mem_union.mp sz with t|t
    · exact ⟨z,t,z,qz,Or.inl rfl⟩
    obtain ⟨k,hk,sk⟩ := hit
    exact ⟨k,sk,z,qz,Or.inr ⟨t,hk⟩⟩
  obtain ⟨k,sk,qk⟩ := oldq
  exact g.intersect _ _ (Pre.shut g hs p) (Pre.shut g hs q)
    (Pre.separate dis both) ⟨x,px,m⟩ old sk qk

theorem Good.small (g : Good D b S R) (hs : J.card ≤ D)
    (hit : ∃ i ∈ J, i ∈ S) : Good D b (S ∪ J) (Step D b J R) where
  ends := fun {_ _} e => Step.ends g e
  large := g.large.trans (card_le_card subset_union_left)
  pair := fun {_ _ _} e hz => Step.small_pair g hs hit e hz
  degree := fun {_} hx => Step.small_degree g hs hit hx
  lights := Step.small_lights g hs
  intersect := fun P Q p q dis {_ _ _} px e sz qz =>
    Step.small_intersect g hs hit P Q p q dis px e sz qz

end Msverify.K3.RankArrows

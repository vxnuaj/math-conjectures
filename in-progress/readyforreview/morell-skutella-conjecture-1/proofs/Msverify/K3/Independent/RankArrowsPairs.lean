/- Companion pairs traveling forward on the complement of a parallel class.
   One member of the pair originated at the small event, the other at a
   free exterior slot. The graph forgets their order but the application
   below retains a choice of origin for each edge. -/
import Msverify.K3.Independent.RankArrowsDefs

namespace Msverify.K3.RankArrows

open Finset

variable {ι : Type*} {D : ℕ} {R R' : ι → ι → Prop} {A O J W Z : Finset ι}
  {x y z : ι}

/-- A complete multipartite graph on W in which each class misses
every set of size above D at some vertex. Equivalently, each class
has size at most D. -/
structure Pairs (D : ℕ) (W : Finset ι) (R : ι → ι → Prop) : Prop where
  ends : ∀ ⦃x y⦄, R x y → x ∈ W ∧ y ∈ W ∧ x ≠ y
  flip : ∀ ⦃x y⦄, R x y → R y x
  triangle : ∀ ⦃x y z⦄, R x y → z ∈ W → R z x ∨ R z y
  touch : ∀ x ∈ W, ∀ T ⊆ W, D < T.card → ∃ y ∈ T, R x y

def Cover (D : ℕ) (W : Finset ι) (R : ι → ι → Prop) : Prop :=
  ∃ r : ι → ι → Prop, Pairs D W r ∧ ∀ ⦃x y⦄, r x y → R x y

theorem Cover.meet (h : Cover D W R) (hx : x ∈ W) (sub : J ⊆ W)
    (large : D < J.card) : ∃ y ∈ J, R x y := by
  obtain ⟨_,g,inc⟩ := h
  obtain ⟨y,yj,e⟩ := g.touch x hx _ sub large
  exact ⟨y,yj,inc e⟩

theorem Cover.mono (h : Cover D W R)
    (f : ∀ x ∈ W, ∀ y ∈ W, x ≠ y → R x y → R' x y) : Cover D W R' := by
  obtain ⟨_,g,inc⟩ := h
  exact ⟨_,g,fun _ _ e => f _ (g.ends e).1 _ (g.ends e).2.1 (g.ends e).2.2 (inc e)⟩

theorem Step.reverse (g : Pairs D W R) (e : Step D (D+1) J R x y) :
    Step D (D+1) J R y x := by
  obtain ⟨ne,one,two,i,j,a,m,n⟩ := e
  exact ⟨ne.symm,fun t => (one t).symm,fun a b => two b a,_,_,g.flip a,n,m⟩

theorem Pairs.step_from (_g : Pairs D W R)
    (hx : x ∈ J) (hy : y ∉ J) (e : R x y) : Step D (D+1) J R x y :=
  (Step.from hx hy).mpr ⟨_,hx,e⟩

theorem Pairs.step_single (g : Pairs D W R)
    (small : J.card ≤ D) (hy : y ∉ J) (e : R x y) : Step D (D+1) J R x y :=
  ⟨(g.ends e).2.2,fun t => (small.not_gt t).elim,fun _ t => (hy t).elim,
    _,_,e,Or.inl rfl,Or.inl rfl⟩

theorem Pairs.large_inside (g : Pairs D W R) (sub : J ⊆ W)
    (big : D < J.card) (hx : x ∈ J) (hy : y ∈ J) (ne : x ≠ y) :
    Step D (D+1) J R x y := by
  obtain ⟨i,hi,e⟩ := g.touch x (sub hx) _ sub big
  exact (Step.inside hx hy).mpr ⟨ne,big,_,hx,_,hi,e⟩

theorem Pairs.large_across (g : Pairs D W R) (sub : J ⊆ W)
    (big : D < J.card) (hx : x ∈ J) (hy : y ∉ J) (wy : y ∈ W) :
    Step D (D+1) J R x y := by
  obtain ⟨i,hi,e⟩ := g.touch y wy _ sub big
  exact (Step.from hx hy).mpr ⟨i,hi,g.flip e⟩

theorem Pairs.step_triangle (g : Pairs D W R) (sub : J ⊆ W) (wz : z ∈ W)
    (e : Step D (D+1) J R x y) :
    Step D (D+1) J R z x ∨ Step D (D+1) J R z y := by
  by_cases iz : z ∈ J
  · by_cases ix : x ∈ J
    · by_cases iy : y ∈ J
      · by_cases t : z = x
        · subst z; exact Or.inr e
        exact Or.inl (g.large_inside sub (e.2.2.1 ix iy) iz ix t)
      exact Or.inr ((Step.from iz iy).mpr ((Step.from ix iy).mp e))
    by_cases iy : y ∈ J
    · exact Or.inl ((Step.from iz ix).mpr ((Step.from iy ix).mp (e.reverse g)))
    have small : J.card ≤ D :=
      le_of_not_gt fun big => (e.2.1 big).elim ix iy
    have edge := ((Step.out small ix iy).mp e).1
    exact (g.triangle edge wz).imp (g.step_from iz ix) (g.step_from iz iy)
  by_cases small : J.card ≤ D
  · obtain ⟨_,_,_,i,j,old,u,v⟩ := e
    have transfer (k w : ι) (mv : Forward.Exchange J k w) (a : R z w) :
        Step D (D+1) J R z k := by
      rcases mv with rfl|⟨ik,iw⟩
      · exact (g.step_single small iz (g.flip a)).reverse g
      exact (Step.into iz ik).mpr ⟨_,iw,a⟩
    exact (g.triangle old wz).imp (transfer _ _ u) (transfer _ _ v)
  have big := lt_of_not_ge small
  exact (e.2.1 big).imp (fun ix => (g.large_across sub big ix iz wz).reverse g)
    (fun iy => (g.large_across sub big iy iz wz).reverse g)

variable [DecidableEq ι]

theorem Cover.start (dis : Disjoint A O) (a : A.card ≤ D) (o : O.card ≤ D)
    (f : ∀ x ∈ A, ∀ y ∈ O, R x y ∧ R y x) : Cover D (A ∪ O) R := by
  let r (x y : ι) := (x ∈ A ∧ y ∈ O) ∨ (y ∈ A ∧ x ∈ O)
  refine ⟨r,?_,fun x y e => e.elim (fun h => (f _ h.1 _ h.2).1)
    (fun h => (f _ h.1 _ h.2).2)⟩
  constructor
  · rintro x y (⟨xa,yo⟩|⟨ya,xo⟩)
    · exact ⟨mem_union_left _ xa,mem_union_right _ yo,
        fun t => disjoint_left.mp dis (t ▸ xa) yo⟩
    exact ⟨mem_union_right _ xo,mem_union_left _ ya,
      fun t => disjoint_left.mp dis (t.symm ▸ ya) xo⟩
  · intro x y e; exact Or.symm e
  · intro x y z e hz
    unfold r at *
    rw [mem_union] at hz
    tauto
  intro x hx T sub big
  by_contra! no
  rcases mem_union.mp hx with xa|xo
  · have h : T ⊆ A := fun y hy =>
      (mem_union.mp (sub hy)).resolve_right fun yo => no _ hy (Or.inl ⟨xa,yo⟩)
    exact big.not_ge ((card_le_card h).trans a)
  have h : T ⊆ O := fun y hy =>
    (mem_union.mp (sub hy)).resolve_left fun ya => no _ hy (Or.inr ⟨ya,xo⟩)
  exact big.not_ge ((card_le_card h).trans o)

theorem Pairs.step_touch (g : Pairs D W R) (sub : J ⊆ W) (room : W.card < 2*D)
    (wx : x ∈ W) (T : Finset ι) (wt : T ⊆ W) (big : D < T.card) :
    ∃ y ∈ T, Step D (D+1) J R x y := by
  by_cases small : J.card ≤ D
  · obtain ⟨y,yt,e⟩ := g.touch _ wx _ wt big
    by_cases ix : x ∈ J
    · by_cases iy : y ∈ J
      · obtain ⟨z,zt,nz⟩ : ∃ z ∈ T, z ∉ J := by
          by_contra! h
          exact big.not_ge ((card_le_card (show T ⊆ J from fun _ k => h _ k)).trans small)
        refine ⟨z,zt,(Step.from ix nz).mpr ?_⟩
        exact (g.triangle e (wt zt)).elim (fun a => ⟨_,ix,g.flip a⟩)
          (fun a => ⟨_,iy,g.flip a⟩)
      exact ⟨y,yt,g.step_single small iy e⟩
    exact ⟨y,yt,(g.step_single small ix (g.flip e)).reverse g⟩
  have hj := lt_of_not_ge small
  by_cases ix : x ∈ J
  · obtain ⟨y,yt,e⟩ := g.touch _ wx _ wt big
    refine ⟨y,yt,?_⟩
    by_cases iy : y ∈ J
    · exact g.large_inside sub hj ix iy (g.ends e).2.2
    exact g.large_across sub hj ix iy (wt yt)
  obtain ⟨y,yt,iy⟩ : ∃ y ∈ T, y ∈ J := by
    by_contra! no
    have h := card_le_card (union_subset wt sub)
    rw [card_union_of_disjoint (disjoint_left.mpr (fun i ti ji => no i ti ji))] at h
    omega
  exact ⟨y,yt,(g.large_across sub hj iy ix wx).reverse g⟩

/-- Forward movement restricts the ground set to Z. One event may
lose any subset of its own slots to the growing point. -/
theorem Cover.push (h : Cover D W R) (jw : J ⊆ W) (zw : Z ⊆ W)
    (room : W.card < 2*D)
    (move : ∀ x ∈ Z, ∀ y ∈ Z, x ≠ y →
      (D < J.card → x ∈ J ∨ y ∈ J) → (x ∈ J → y ∈ J → D < J.card) →
      ∀ i ∈ W, ∀ j ∈ W, i ≠ j → R i j →
        Forward.Exchange J x i → Forward.Exchange J y j → R' x y) :
    Cover D Z R' := by
  obtain ⟨r,g,inc⟩ := h
  let r' (x y : ι) := x ∈ Z ∧ y ∈ Z ∧ Step D (D+1) J r x y
  refine ⟨r',?_,?_⟩
  · constructor
    · intro x y e; exact ⟨e.1,e.2.1,e.2.2.1⟩
    · intro x y e; exact ⟨e.2.1,e.1,e.2.2.reverse g⟩
    · intro x y z e hz
      exact (g.step_triangle jw (zw hz) e.2.2).imp
        (fun a => ⟨hz,e.1,a⟩) (fun a => ⟨hz,e.2.1,a⟩)
    intro x hx T sub big
    obtain ⟨y,yt,a⟩ := g.step_touch jw room (zw hx) _ (sub.trans zw) big
    exact ⟨_,yt,hx,sub yt,a⟩
  rintro x y ⟨hx,hy,ne,one,two,i,j,e,m,n⟩
  obtain ⟨si,sj,d⟩ := g.ends e
  exact move _ hx _ hy ne one two _ si _ sj d (inc e) m n

end Msverify.K3.RankArrows

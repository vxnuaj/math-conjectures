/-
The recursive edge version of directed series-parallel graphs, as in
Almoghrabi–Skutella–Warode arXiv:2412.05182v2, §2, p. 5.
A block records its two ends, its interior vertices and its arc identities.
-/
import Msverify.Question

namespace Msverify.SeriesParallel

variable {V A : Type*} [DecidableEq V] [DecidableEq A]
  {tail head : A → V} {p m q v : V} {U W : Finset V} {F G : Finset A}

/-- The vertex set represented by `Block tail head p q U F` is
`insert p (insert q U)`. Children share exactly the indicated junctions. -/
inductive Block (tail head : A → V) : V → V → Finset V → Finset A → Prop
  | arc (a : A) (ne : tail a ≠ head a) : Block tail head (tail a) (head a) ∅ {a}
  | series {p m q : V} {U W : Finset V} {F G : Finset A}
      (left : Block tail head p m U F) (right : Block tail head m q W G)
      (ne : p ≠ q) (hq : q ∉ U) (hp : p ∉ W) (dw : Disjoint U W) (dg : Disjoint F G) :
      Block tail head p q (insert m (U ∪ W)) (F ∪ G)
  | parallel {p q : V} {U W : Finset V} {F G : Finset A}
      (left : Block tail head p q U F) (right : Block tail head p q W G)
      (dw : Disjoint U W) (dg : Disjoint F G) : Block tail head p q (U ∪ W) (F ∪ G)

/-- All arcs belong to one two-terminal construction. Vertices off
the resulting block are permitted and necessarily isolated. -/
def Graph [Fintype A] (tail head : A → V) : Prop :=
  ∃ p q U, Block tail head p q U Finset.univ

private theorem insert_union_left (hm : v ∈ U) : v ∈ insert m (U ∪ W) := by
  exact Finset.mem_insert_of_mem (Finset.mem_union_left W hm)

private theorem insert_union_right (hm : v ∈ W) : v ∈ insert m (U ∪ W) := by
  exact Finset.mem_insert_of_mem (Finset.mem_union_right U hm)

theorem Block.shape (B : Block tail head p q U F) :
    p ≠ q ∧ p ∉ U ∧ q ∉ U ∧
    ∀ a ∈ F, (tail a = p ∨ tail a ∈ U) ∧ (head a = q ∨ head a ∈ U) := by
  induction B with
  | arc a ne => simp [ne]
  | @series p m q U W F G _ _ ne hq hp _ _ l r =>
    refine ⟨ne, by simp [l.1,l.2.1,hp], by simp [r.1.symm,r.2.2.1,hq], ?_⟩
    intro a ha
    rcases Finset.mem_union.mp ha with h|h
    · obtain ⟨ht,hh⟩ := l.2.2.2 a h
      exact ⟨ht.imp_right insert_union_left, Or.inr (Finset.mem_insert.mpr
        (hh.imp_right (Finset.mem_union_left _)))⟩
    · obtain ⟨ht,hh⟩ := r.2.2.2 a h
      exact ⟨Or.inr (Finset.mem_insert.mpr (ht.imp_right (Finset.mem_union_right _))),
        hh.imp_right insert_union_right⟩
  | parallel _ _ _ _ l r =>
    refine ⟨l.1, by simp [l.2.1,r.2.1], by simp [l.2.2.1,r.2.2.1], ?_⟩
    intro a ha
    rcases Finset.mem_union.mp ha with h|h
    · obtain ⟨ht,hh⟩ := l.2.2.2 a h
      exact ⟨ht.imp_right (Finset.mem_union_left _), hh.imp_right (Finset.mem_union_left _)⟩
    · obtain ⟨ht,hh⟩ := r.2.2.2 a h
      exact ⟨ht.imp_right (Finset.mem_union_right _), hh.imp_right (Finset.mem_union_right _)⟩

variable {M : Type*} [AddCommGroup M]

/-- Outflow minus inflow, restricted to the specified arcs. -/
def net (tail head : A → V) (F : Finset A) (x : A → M) (v : V) : M :=
  ∑ a ∈ F, ((if tail a = v then x a else 0) - (if head a = v then x a else 0))

omit [DecidableEq A] in
theorem net_all [Fintype A] (x : A → M) (v : V) :
    net tail head Finset.univ x v = div tail head x v := by
  rw [net, Finset.sum_sub_distrib, div, Finset.sum_filter, Finset.sum_filter]

theorem net_union (dg : Disjoint F G) (x : A → M) (v : V) :
    net tail head (F ∪ G) x v = net tail head F x v + net tail head G x v :=
  Finset.sum_union dg

theorem net_merge (dg : Disjoint F G) (x y : A → M) (v : V) :
    net tail head (F ∪ G) (fun a => if a ∈ F then x a else y a) v =
      net tail head F x v + net tail head G y v := by
  rw [net_union dg]
  congr 1
  · exact Finset.sum_congr rfl fun a ha => by simp [ha]
  · exact Finset.sum_congr rfl fun a ha => by simp [Finset.disjoint_right.mp dg ha]

theorem Block.off (B : Block tail head p q U F) (x : A → M) (hp : v ≠ p)
    (hq : v ≠ q) (hv : v ∉ U) : net tail head F x v = 0 := by
  apply Finset.sum_eq_zero
  intro a ha
  obtain ⟨ht,hh⟩ := B.shape.2.2.2 a ha
  have h₁ : tail a ≠ v := by rintro rfl; exact ht.elim hp hv
  have h₂ : head a ≠ v := by rintro rfl; exact hh.elim hq hv
  simp [h₁,h₂]

theorem Block.signs (B : Block tail head p q U F) {x : A → ℝ} (hx : ∀ a, 0 ≤ x a) :
    0 ≤ net tail head F x p ∧ 0 ≤ -net tail head F x q := by
  obtain ⟨ne,hp,hq,ha⟩ := B.shape
  constructor
  · apply Finset.sum_nonneg
    intro a h
    have hh : head a ≠ p := by rintro rfl; exact (ha a h).2.elim ne hp
    simp only [if_neg hh, sub_zero]
    split <;> simp [hx]
  · apply neg_nonneg.mpr
    apply Finset.sum_nonpos
    intro a h
    have ht : tail a ≠ q := by rintro rfl; exact (ha a h).1.elim ne.symm hq
    simp only [if_neg ht, zero_sub]
    split <;> simp [hx]

/-- Without internal supply the exit cannot carry more than the entrance. -/
theorem Block.through [Fintype V] (B : Block tail head p q U F) (x : A → ℝ)
    (h : ∀ v ∈ U, net tail head F x v ≤ 0) :
    -net tail head F x q ≤ net tail head F x p := by
  have hz : ∑ v, net tail head F x v = 0 := by
    unfold net
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro a _
    rw [Finset.sum_sub_distrib]
    simp
  obtain ⟨ne,hp,hq,_⟩ := B.shape
  have he : ∑ v ∈ insert p (insert q U), net tail head F x v = 0 := by
    rw [← hz]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro v _ hv
    simp at hv
    exact B.off x hv.1 hv.2.1 hv.2.2
  rw [Finset.sum_insert (by simp [ne,hp]), Finset.sum_insert hq] at he
  linarith [Finset.sum_nonpos h]

/- The literal arc-set union in the recursive definition also works if
the children are not explicitly required to have disjoint arc sets. -/
theorem Block.series_union (L : Block tail head p m U F) (R : Block tail head m q W G)
    (ne : p ≠ q) (hq : q ∉ U) (hp : p ∉ W) (dw : Disjoint U W) :
    Block tail head p q (insert m (U ∪ W)) (F ∪ G) := by
  refine Block.series L R ne hq hp dw (Finset.disjoint_left.mpr ?_)
  intro a hf hg
  rcases (L.shape.2.2.2 a hf).1 with h|h <;> rcases (R.shape.2.2.2 a hg).1 with k|k
  · exact L.shape.1 (h.symm.trans k)
  · exact hp (h ▸ k)
  · exact L.shape.2.2.1 (k ▸ h)
  · exact Finset.disjoint_left.mp dw h k

/-- Removing direct arcs preserves all interior vertices. The only case
where no block remains is an empty arc set with no interior vertices. -/
theorem Block.remove_direct (B : Block tail head p q U F) (X : Finset A)
    (h : ∀ a ∈ F, a ∈ X → tail a = p ∧ head a = q) :
    Block tail head p q U (F \ X) ∨ F \ X = ∅ ∧ U = ∅ := by
  induction B with
  | arc a ne =>
    by_cases ha : a ∈ X
    · exact Or.inr ⟨Finset.sdiff_eq_empty_iff_subset.mpr (Finset.singleton_subset_iff.mpr ha),rfl⟩
    · rw [Finset.sdiff_eq_self_of_disjoint (Finset.disjoint_singleton_left.mpr ha)]
      exact Or.inl (.arc a ne)
  | @series p m q U W F G L R ne hq hp dw dg _ _ =>
    have hd : Disjoint (F ∪ G) X := by
      refine Finset.disjoint_left.mpr ?_
      intro a ha hx
      obtain ⟨ht,hh⟩ := h a ha hx
      rcases Finset.mem_union.mp ha with hf|hg
      · rcases (L.shape.2.2.2 a hf).2 with hm|hu
        · exact R.shape.1 (hm.symm.trans hh)
        · exact hq (hh ▸ hu)
      · rcases (R.shape.2.2.2 a hg).1 with hm|hw
        · exact L.shape.1 (ht.symm.trans hm)
        · exact hp (ht ▸ hw)
    rw [Finset.sdiff_eq_self_of_disjoint hd]
    exact Or.inl (.series L R ne hq hp dw dg)
  | @parallel p q U W F G L R dw dg il ir =>
    rw [Finset.union_sdiff_distrib]
    have l := il (fun a ha => h a (Finset.mem_union_left G ha))
    have r := ir (fun a ha => h a (Finset.mem_union_right F ha))
    rcases l with l|⟨hf,hu⟩ <;> rcases r with r|⟨hg,hw⟩
    · exact Or.inl (.parallel l r dw (dg.mono Finset.sdiff_subset Finset.sdiff_subset))
    · exact Or.inl (by simpa [hg,hw] using l)
    · exact Or.inl (by simpa [hf,hu] using r)
    · exact Or.inr (by simp [hf,hu,hg,hw])

theorem Block.parallel_union (L : Block tail head p q U F) (R : Block tail head p q W G)
    (dw : Disjoint U W) : Block tail head p q (U ∪ W) (F ∪ G) := by
  have direct (a : A) (hf : a ∈ F) (hg : a ∈ G) : tail a = p ∧ head a = q := by
    obtain ⟨lt,lh⟩ := L.shape.2.2.2 a hf
    obtain ⟨rt,rh⟩ := R.shape.2.2.2 a hg
    exact ⟨lt.elim id (fun hu => rt.resolve_right (Finset.disjoint_left.mp dw hu)),
      lh.elim id (fun hu => rh.resolve_right (Finset.disjoint_left.mp dw hu))⟩
  rw [← Finset.sdiff_union_self_eq_union (s := F) (t := G)]
  rcases L.remove_direct G direct with l|⟨hf,hu⟩
  · exact .parallel l R dw (Finset.disjoint_left.mpr (fun _ ha => (Finset.mem_sdiff.mp ha).2))
  · simpa [hf,hu] using R

end Msverify.SeriesParallel

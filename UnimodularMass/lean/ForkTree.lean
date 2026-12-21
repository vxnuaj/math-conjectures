import StepRecursion

/-! Binary trees of disjoint sets of leaves. A fork records both children.
Its observations are the sum at the parent and the sum at the first child. -/
noncomputable section
open Finset Real
namespace Mass.Hierarchy

abbrev Fork (I : Type) := Finset I × Finset I

variable {I : Type} [DecidableEq I] {U V : Finset I} {F G : Finset (Fork I)}

def join (U V : Finset I) (F G : Finset (Fork I)) := insert (U,V) (F ∪ G)

inductive Tree : Finset I → Finset (Fork I) → Prop
  | leaf (i : I) : Tree {i} ∅
  | branch {U V : Finset I} {F G : Finset (Fork I)} : Tree U F → Tree V G →
      Disjoint U V → Tree (U ∪ V) (join U V F G)

def nodes (U : Finset I) (F : Finset (Fork I)) :=
  insert U (F.biUnion fun e => {e.1,e.2})

theorem root (U : Finset I) (F : Finset (Fork I)) : U ∈ nodes U F := mem_insert_self _ _

theorem leafNodes (i : I) : nodes {i} (∅ : Finset (Fork I)) = {{i}} := by simp [nodes]

theorem branchNodes (U V : Finset I) (F G : Finset (Fork I)) :
    nodes (U ∪ V) (join U V F G) = insert (U ∪ V) (nodes U F ∪ nodes V G) := by
  ext A
  simp only [nodes,join,mem_insert,mem_union,mem_biUnion,mem_singleton]
  simp only [exists_or,or_and_right,exists_eq_left]
  simp only [or_assoc,or_left_comm]

namespace Tree

theorem nonempty (t : Tree U F) : U.Nonempty := by
  induction t with
  | leaf i => exact singleton_nonempty i
  | branch _ _ _ a _ => exact a.mono subset_union_left

theorem contains (t : Tree U F) {i : I} (hi : i ∈ U) : {i} ∈ nodes U F := by
  induction t with
  | leaf j =>
    rw [mem_singleton] at hi
    subst i
    exact root _ _
  | branch _ _ _ a b =>
    rw [branchNodes]
    exact mem_insert_of_mem (mem_union.mpr ((mem_union.mp hi).imp a b))

theorem sub (t : Tree U F) {A : Finset I} (hA : A ∈ nodes U F) : A ⊆ U := by
  induction t with
  | leaf i =>
    rw [leafNodes,mem_singleton] at hA
    exact subset_of_eq hA
  | branch _ _ _ a b =>
    rw [branchNodes,mem_insert,mem_union] at hA
    rcases hA with rfl|e|e
    · exact Subset.rfl
    · exact (a e).trans subset_union_left
    · exact (b e).trans subset_union_right

theorem children (t : Tree U F) {e : Fork I} (he : e ∈ F) :
    e.1 ∈ nodes U F ∧ e.2 ∈ nodes U F ∧ e.1 ∪ e.2 ∈ nodes U F ∧
    Disjoint e.1 e.2 ∧ e.1.Nonempty ∧ e.2.Nonempty := by
  induction t with
  | leaf => contradiction
  | @branch U V F G l r d a b =>
    rw [branchNodes]
    rcases mem_insert.mp he with rfl|p
    · exact ⟨mem_insert_of_mem (mem_union_left _ (root _ _)),
        mem_insert_of_mem (mem_union_right _ (root _ _)),mem_insert_self _ _,d,
        l.nonempty,r.nonempty⟩
    rcases mem_union.mp p with i|i
    · obtain ⟨x,y,z,c⟩ := a i
      exact ⟨mem_insert_of_mem (mem_union_left _ x),mem_insert_of_mem (mem_union_left _ y),
        mem_insert_of_mem (mem_union_left _ z),c⟩
    · obtain ⟨x,y,z,c⟩ := b i
      exact ⟨mem_insert_of_mem (mem_union_right _ x),mem_insert_of_mem (mem_union_right _ y),
        mem_insert_of_mem (mem_union_right _ z),c⟩

theorem disjoint (s : Tree U F) (t : Tree V G) (d : Disjoint U V) : Disjoint F G := by
  apply disjoint_left.mpr
  intro e a b
  obtain ⟨i,hi⟩ := (s.children a).2.2.2.2.1
  exact disjoint_left.mp d (s.sub (s.children a).1 hi) (t.sub (t.children b).1 hi)

theorem joinSum {M : Type} [AddCommMonoid M] (s : Tree U F) (t : Tree V G)
    (d : Disjoint U V) (f : Fork I → M) :
    ∑ e ∈ join U V F G, f e = f (U,V) + (∑ e ∈ F, f e) + ∑ e ∈ G, f e := by
  have ne : (U,V) ∉ F ∪ G := by
    intro a
    rcases mem_union.mp a with e|e
    · obtain ⟨i,hi⟩ := t.nonempty
      exact disjoint_left.mp d (s.sub (s.children e).2.1 hi) hi
    obtain ⟨i,hi⟩ := s.nonempty
    exact disjoint_left.mp d hi (t.sub (t.children e).1 hi)
  rw [join,sum_insert ne,sum_union (s.disjoint t d),add_assoc]

theorem existsOfNonempty (h : U.Nonempty) : ∃ F, Tree U F := by
  induction U using Finset.induction_on with
  | empty => simp at h
  | @insert i U hi ih =>
    rcases U.eq_empty_or_nonempty with e|ne
    · subst U; exact ⟨_,leaf i⟩
    obtain ⟨F,t⟩ := ih ne
    rw [← singleton_union]
    exact ⟨_,branch (leaf i) t (disjoint_singleton_left.mpr hi)⟩
end Tree
end Mass.Hierarchy

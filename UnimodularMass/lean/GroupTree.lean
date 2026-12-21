import HierarchyLaw
/-! A hierarchy can include every block of a partition. -/
noncomputable section
open Finset Real
namespace Mass.Hierarchy
variable {I : Type} [DecidableEq I] {U V A X Y : Finset I} {F G : Finset (Fork I)}
  {z : I → ℝ} {b : ℤ}

variable {J : Type} [DecidableEq J] {tag : I → J}

theorem joinMany (A : Finset J) (s : A.Nonempty)
    (g : J → Finset I) (ne : ∀ j, (g j).Nonempty)
    (d : ∀ i j, i ≠ j → Disjoint (g i) (g j)) :
    ∃ F, Tree (A.biUnion g) F ∧ ∀ j ∈ A, g j ∈ nodes (A.biUnion g) F := by
  induction A using Finset.induction_on with
  | empty => simp at s
  | @insert i A n ih =>
    obtain ⟨F,t⟩ := Tree.existsOfNonempty (ne i)
    rcases A.eq_empty_or_nonempty with e|a
    · subst A
      simp only [insert_empty_eq,singleton_biUnion]
      exact ⟨F,t,by simpa using root (g i) F⟩
    obtain ⟨G,r,h⟩ := ih a
    have dis : Disjoint (g i) (A.biUnion g) := by
      apply disjoint_left.mpr
      intro x hx m
      obtain ⟨j,hj,mj⟩ := mem_biUnion.mp m
      exact disjoint_left.mp (d i j (by rintro rfl; contradiction)) hx mj
    rw [biUnion_insert]
    refine ⟨_,Tree.branch t r dis,fun j hj => ?_⟩
    rw [branchNodes]
    apply mem_insert_of_mem
    rcases mem_insert.mp hj with rfl|m
    · exact mem_union_left _ (root _ _)
    exact mem_union_right _ (h _ m)

theorem grouped [Fintype I] [Fintype J] [Nonempty J] (tag : I → J)
    (s : Function.Surjective tag) :
    ∃ F, Tree univ F ∧ ∀ j, byLabel tag j ∈ nodes univ F := by
  have mem (j i) : i ∈ byLabel tag j ↔ tag i = j := by simp [byLabel]
  have eq : univ.biUnion (byLabel tag) = univ := by
    ext i; simp [mem_biUnion,mem]
  have ne (j) : (byLabel tag j).Nonempty := by
    obtain ⟨i,h⟩ := s j
    exact ⟨i,(mem _ _).mpr h⟩
  have d (i j) (h : i ≠ j) : Disjoint (byLabel tag i) (byLabel tag j) :=
    disjoint_left.mpr fun k a b => h (((mem i k).mp a).symm.trans ((mem j k).mp b))
  simpa only [eq,mem_univ,forall_true_left] using joinMany univ univ_nonempty (byLabel tag) ne d

end Mass.Hierarchy

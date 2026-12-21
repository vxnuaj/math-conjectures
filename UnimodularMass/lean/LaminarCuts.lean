import TreeScenarios
/-! Binary refinements of a laminar family. Empty sets need no tree node. -/
noncomputable section
open Finset Matrix Real
open scoped Matrix
namespace Mass.Laminar
open Hierarchy
variable {n r : ℕ} {A : Mat r n}
variable {I K : Type} [DecidableEq I] [Fintype I] [DecidableEq K] [Fintype K]

def nested {J : Type} (s : J → Finset I) :=
  ∀ i j, s i ⊆ s j ∨ s j ⊆ s i ∨ Disjoint (s i) (s j)

omit [Fintype I] in
theorem refineOn {J : Type} [Fintype J] [DecidableEq J] {s : J → Finset I}
    (lam : nested s) (U : Finset I) (ne : U.Nonempty) :
    ∃ F, Tree U F ∧ ∀ j, (s j).Nonempty → s j ⊆ U → s j ∈ nodes U F := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    let D := univ.filter (fun j => (s j).Nonempty ∧ s j ⊂ U)
    have mem (j) : j ∈ D ↔ (s j).Nonempty ∧ s j ⊂ U := by simp [D]
    rcases D.eq_empty_or_nonempty with e|a
    · obtain ⟨F,t⟩ := Tree.existsOfNonempty ne
      refine ⟨F,t,fun j nj sj => ?_⟩
      have g : s j = U := by
        by_contra n
        have k := (mem j).mpr ⟨nj,Finset.ssubset_iff_subset_ne.mpr ⟨sj,n⟩⟩
        simp [e] at k
      rw [g]; exact root _ _
    obtain ⟨i,hi,mx⟩ := exists_max_image D (fun j => (s j).card) a
    obtain ⟨ni,si⟩ := (mem i).mp hi
    obtain ⟨F,t,c⟩ := ih _ si ni
    obtain ⟨G,v,d⟩ := ih _ (sdiff_ssubset si.1 ni) (sdiff_nonempty.mpr si.2)
    have e := union_sdiff_of_subset si.1
    have h := Tree.branch t v disjoint_sdiff_self_right
    refine ⟨_,e ▸ h,fun j nj sj => ?_⟩
    by_cases eq : s j = U
    · rw [eq]; exact root _ _
    have hj := (mem _).mpr ⟨nj,Finset.ssubset_iff_subset_ne.mpr ⟨sj,eq⟩⟩
    have g : s j ∈ nodes (s i ∪ U \ s i) (join (s i) (U \ s i) F G) := by
      rw [branchNodes]
      apply mem_insert_of_mem
      rcases lam j i with a|b|b
      · exact mem_union_left _ (c _ nj a)
      · exact mem_union_left _ (c _ nj (subset_of_eq (eq_of_subset_of_card_le b (mx _ hj)).symm))
      exact mem_union_right _ (d _ nj (subset_sdiff.mpr ⟨sj,b⟩))
    rwa [e] at g

theorem refinement [Nonempty I] {J : Type} [Fintype J] [DecidableEq J] {s : J → Finset I}
    (lam : nested s) :
    ∃ F, Tree univ F ∧ ∀ i, s i = ∅ ∨ s i ∈ nodes univ F := by
  obtain ⟨F,t,k⟩ := refineOn lam _ univ_nonempty
  exact ⟨F,t,fun i => (s i).eq_empty_or_nonempty.imp_right fun ne => k i ne (subset_univ _)⟩

end Mass.Laminar

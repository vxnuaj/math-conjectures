import Bipartite.Connectivity

/-! A tree is a minimal connected graph. By the spanning criterion,
    minimal connectivity says precisely that no column belongs to
    the span of the other columns. -/

noncomputable section
open Finset Sum
namespace Ferrers.Bipartite
variable {A B : Type} [DecidableEq A] [DecidableEq B] {T : Finset (A × B)}

omit [DecidableEq A] [DecidableEq B] in
theorem graph_mono {E : Finset (A × B)} (h : T ⊆ E) : graph T ≤ graph E := by
  rintro (a|b) (c|d) ha
  · exact False.elim ha
  · exact h (show (a,d) ∈ T from ha)
  · exact h (show (c,b) ∈ T from ha)
  · exact False.elim ha

theorem minimal_iff :
    (graph T).IsTree ↔ (graph T).Connected ∧
      ∀ e ∈ T, ¬ (graph (T.erase e)).Connected := by
  rw [SimpleGraph.isTree_iff_minimal_connected]
  constructor
  · rintro ⟨hc,hm⟩
    refine ⟨hc, ?_⟩
    rintro ⟨a,b⟩ he ht
    exact notMem_erase (a,b) T
      (hm ht (graph_mono (erase_subset _ _)) (show (graph T).Adj (inl a) (inr b) from he))
  · rintro ⟨hc,hm⟩
    refine ⟨hc, ?_⟩
    intro G hG hle
    have keep (a : A) (b : B) (he : (a,b) ∈ T) : G.Adj (inl a) (inr b) := by
      by_contra hn
      apply hm _ he
      apply hG.mono
      rintro (c|d) (i|j) ha
      · exact False.elim (hle ha)
      · apply mem_erase.mpr
        refine ⟨?_, hle ha⟩
        rintro h
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
        exact hn ha
      · apply mem_erase.mpr
        refine ⟨?_, hle ha⟩
        rintro h
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
        exact hn ha.symm
      · exact False.elim (hle ha)
    rintro (a|b) (c|d) ha
    · exact False.elim ha
    · exact keep a d ha
    · exact (keep c b ha).symm
    · exact False.elim ha

theorem facets_erase (T : Finset (A × B)) (e : A × B) :
    facets A B (T.erase e) = (facets A B T).erase (points A B e) :=
  map_erase (points A B).toEmbedding _ _

variable [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]

theorem erase_iff (hc : (graph T).Connected) (e : A × B) :
    (graph (T.erase e)).Connected ↔ col ℚ (points A B e) ∈ columns ℚ (T.erase e) := by
  refine ⟨fun h => ?_, fun he => ?_⟩
  · rw [columns_eq ℚ h]
    exact Submodule.subset_span (Set.mem_range_self _)
  apply (spanning_iff ℚ).mp
  refine le_antisymm (columns_le ℚ _) ?_
  rw [← columns_eq ℚ hc]
  apply Submodule.span_le.mpr
  rintro _ ⟨p,hp,rfl⟩
  by_cases h : p = points A B e
  · subst p
    exact he
  · apply Submodule.subset_span
    refine ⟨p,?_,rfl⟩
    rw [facets_erase]
    exact mem_erase.mpr ⟨h,hp⟩

theorem tree_iff (T : Finset (A × B)) :
    Tree (facets A B T) ↔ (graph T).IsTree := by
  rw [minimal_iff]
  change LinearIndepOn ℚ (col ℚ) (facets A B T : Set (Point (Label A B))) ∧
      columns ℚ T = _ ↔ _
  rw [linearIndepOn_iff_notMem_span, spanning_iff, and_comm]
  refine and_congr_right fun hc => ?_
  have h (e : A × B) :
      (graph (T.erase e)).Connected ↔ col ℚ (points A B e) ∈
        Submodule.span ℚ (col ℚ '' ((facets A B T : Set (Point (Label A B))) \
          {points A B e})) := by
    rw [erase_iff hc, columns, facets_erase, coe_erase]
  constructor
  · exact fun hi e he ht => hi _ (mem_facets.mpr he) ((h e).mp ht)
  · intro hi p hp hm
    obtain ⟨e,rfl⟩ := (points A B).surjective p
    exact hi e (mem_facets.mp hp) ((h e).mpr hm)

end Ferrers.Bipartite

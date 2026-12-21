/-
The semantic execution lemmas supply actual attaining intervals.
Here the opposite inequalities show that these are maxima over
all aligned suffixes (with every possible thread opening).
-/
import Msverify.K3.Q1.PC1OrderedModel

namespace Msverify.K3.Q1

private theorem snoc_eq {A : Type*} {l r : List A} {a b : A}
    (h : l ++ [a] = r ++ [b]) : l = r ∧ a = b := by
  have hr := congrArg List.reverse h
  simpa [List.reverse_append, and_comm] using hr

private theorem suffix_snoc {A : Type*} {l r : List A} {a : A}
    (h : ListSuffix l (r ++ [a])) (hn : l ≠ []) :
    ∃ u, ListSuffix u r ∧ l = u ++ [a] := by
  obtain ⟨x,hx⟩ := h
  let u := l.dropLast
  let b := l.getLast hn
  have he : l = u ++ [b] := (List.dropLast_append_getLast hn).symm
  have hh : r ++ [a] = (x ++ u) ++ [b] := by rw [hx,List.append_assoc, ← he]
  obtain ⟨hr,hb⟩ := snoc_eq hh
  exact ⟨u,⟨x,hr⟩,hb.symm ▸ he⟩

variable {p : Parameters} {src : Bool}

namespace S2XExecution

variable {steps : List S2XOrderedStep} {s : S2XState}

theorem prefix_le (e : S2XExecution p src steps s) :
    sourceLevel p src + s2xPrefixScore p steps ≤ s.level := by
  induction e with
  | initial => simp [s2xPrefixScore, sourceLevel_eq_initial]
  | @snoc l r _ a ih =>
    rw [S2XScore.prefix_append_singleton]
    change _ ≤ max _ (r.level - a.gap.adjusted p + a.run.ordinaryScore p)
    exact le_max_of_le_right (by linarith)

theorem internal_le (e : S2XExecution p src steps s)
    {l} (hl : ListSuffix l steps) (hn : l ≠ []) :
    s2xInternalScore p l ≤ s.level := by
  induction e generalizing l with
  | initial => obtain ⟨_,h⟩ := hl; simp at h; exact (hn h.2).elim
  | @snoc t r _ a ih =>
    obtain ⟨u,hu,rfl⟩ := suffix_snoc hl hn
    change _ ≤ max (a.run.ordinaryScore p) (r.level - a.gap.adjusted p + a.run.ordinaryScore p)
    by_cases h : u = []
    · subst u
      rw [List.nil_append,S2XScore.internal_singleton]
      exact le_max_left _ _
    · rw [S2XScore.internal_append_singleton p h]
      exact le_max_of_le_right (by linarith [ih hu h])

theorem greatest (e : S2XExecution p src steps s) :
    IsGreatest {x | S2XLevelMeaning p src steps x} s.level := by
  refine ⟨e.meaning,?_⟩
  rintro _ (rfl | ⟨u,v,h,hn,rfl⟩)
  · exact e.prefix_le
  · exact e.internal_le ⟨u,h⟩ hn

end S2XExecution

namespace PC1Execution

variable {steps : List PC1OrderedStep} {s : PC1State}

theorem ordinary_le (e : PC1Execution p steps s)
    {l} (hl : ListSuffix l steps) (hn : l ≠ []) :
    pc1OrdinaryInternal p l ≤ s.ordinary := by
  induction e generalizing l with
  | initial => obtain ⟨_,h⟩ := hl; simp at h; exact (hn h.2).elim
  | @snoc t r _ a ih =>
    obtain ⟨u,hu,rfl⟩ := suffix_snoc hl hn
    change _ ≤ max (a.run.ordinaryScore p)
      (r.ordinary - a.gap.ordinaryCost p + a.run.ordinaryScore p)
    by_cases h : u = []
    · subst u
      rw [List.nil_append,PC1Score.ordinary_singleton]
      exact le_max_left _ _
    · rw [PC1Score.ordinary_append_singleton p h]
      exact le_max_of_le_right (by linarith [ih hu h])

theorem open_le (e : PC1Execution p steps s)
    {outer l b r} (h : steps = outer ++ l ++ b :: r) :
    pc1OpenInternal p l b r ≤ s.openThread := by
  induction e generalizing outer l b r with
  | initial => simp at h
  | @snoc t st e a ih =>
    change _ ≤ max (a.run.openScore p)
      (max (st.ordinary - a.gap.ordinaryCost p + a.run.openScore p)
        (st.openThread - a.gap.openCost p + a.run.openScore p))
    by_cases hr : r = []
    · subst r
      obtain ⟨ht,rfl⟩ := snoc_eq h
      by_cases hl : l = []
      · subst l
        rw [PC1Score.open_at_singleton]
        exact le_max_left _ _
      · rw [PC1Score.open_after_ordinary p hl]
        have he := e.ordinary_le ⟨outer,ht⟩ hl
        exact le_max_of_le_right (le_max_of_le_left (by linarith))
    · let u := r.dropLast
      let c := r.getLast hr
      have hr' : r = u ++ [c] := (List.dropLast_append_getLast hr).symm
      have hh : t ++ [a] = (outer ++ l ++ b :: u) ++ [c] := by
        rw [h,hr',List.append_assoc (outer ++ l),List.cons_append]
      obtain ⟨ht,ha⟩ := snoc_eq hh
      rw [hr',← ha,PC1Score.open_continue]
      exact le_max_of_le_right (le_max_of_le_right (by linarith [ih ht]))

theorem ordinary_greatest (e : PC1Execution p steps s) :
    IsGreatest {x | PC1OrdinaryMeaning p steps x} s.ordinary := by
  refine ⟨e.ordinaryMeaning,?_⟩
  rintro _ (⟨h,rfl⟩ | ⟨u,v,h,hn,rfl⟩)
  · rcases e.ordinaryMeaning with ⟨_,he⟩ | ⟨l,r,hs,hn,_⟩
    · exact he.ge
    · simp [h] at hs
      exact (hn hs.2).elim
  · exact e.ordinary_le ⟨u,h⟩ hn

theorem open_greatest (e : PC1Execution p steps s) :
    IsGreatest {x | PC1OpenMeaning p steps x} s.openThread := by
  refine ⟨e.openMeaning,?_⟩
  rintro _ (⟨h,rfl⟩ | ⟨u,v,b,r,h,rfl⟩)
  · rcases e.openMeaning with ⟨_,he⟩ | ⟨l,r,b,v,hs,_⟩
    · exact he.ge
    · simp [h] at hs
  · exact e.open_le h

end PC1Execution
end Msverify.K3.Q1

/-
# FiniteRelation.lean — simple chains for finite-relation arguments

The augmenting-path proofs use relations rather than a bundled graph type.
This file records the elementary cycle-erasure fact needed to replace a
reflexive-transitive-chain witness by one with no repeated vertices.
-/
import Msverify.Shared.Basic

namespace Msverify

namespace List

variable {α : Type*} {R : α → α → Prop}

/-- A duplicate occurrence can be displayed as two copies with the material
between and around them made explicit. -/
theorem duplicate_decomposition {x : α} {l : List α}
    (h : List.Duplicate x l) :
    ∃ pre middle post, l = pre ++ x :: middle ++ x :: post := by
  induction h with
  | cons_mem hmem =>
      obtain ⟨pre, post, hsplit⟩ := List.append_of_mem hmem
      exact ⟨[], pre, post, by simp [hsplit]⟩
  | @cons_duplicate y l _ ih =>
      obtain ⟨pre, middle, post, hsplit⟩ := ih
      exact ⟨y :: pre, middle, post, by simp [hsplit]⟩

/-- Removing the closed portion between two equal vertices preserves a
relation chain. -/
theorem IsChain.erase_closed_segment
    {pre middle post : List α} {x : α}
    (h : (pre ++ x :: middle ++ x :: post).IsChain R) :
    (pre ++ x :: post).IsChain R := by
  have hprefix : (pre ++ [x]).IsChain R := by
    have h' : (pre ++ x :: (middle ++ x :: post)).IsChain R := by
      simpa [List.append_assoc] using h
    exact
      (List.isChain_split (R := R) (c := x) (l₁ := pre)
        (l₂ := middle ++ x :: post)).mp h' |>.1
  have hsuffix : (x :: post).IsChain R := by
    have h' : ((pre ++ x :: middle) ++ x :: post).IsChain R := by
      simpa [List.append_assoc] using h
    exact h'.right_of_append
  simpa [List.append_assoc] using
    hprefix.append_overlap (by simpa using hsuffix) (by simp)

/-- Cycle erasure for a finite list: preserve the first and last entries and
the consecutive-edge relation while removing every repeated entry. -/
theorem exists_nodup_isChain_same_ends (l : List α) (hchain : l.IsChain R) :
    ∃ l' : List α,
      l'.Nodup ∧ l'.IsChain R ∧ l'.head? = l.head? ∧ l'.getLast? = l.getLast? := by
  induction hn : l.length using Nat.strongRecOn generalizing l with
  | ind n ih =>
      by_cases hnodup : l.Nodup
      · exact ⟨l, hnodup, hchain, rfl, rfl⟩
      · obtain ⟨x, hx⟩ :=
          (List.exists_duplicate_iff_not_nodup.mpr hnodup)
        obtain ⟨pre, middle, post, hdecomp⟩ :=
          duplicate_decomposition hx
        let shorter : List α := pre ++ x :: post
        have hshorter_chain : shorter.IsChain R := by
          subst l
          exact IsChain.erase_closed_segment hchain
        have hlength : shorter.length < l.length := by
          subst l
          simp [shorter]
        obtain ⟨l', hl'nodup, hl'chain, hl'head, hl'last⟩ :=
          ih shorter.length (by omega) shorter hshorter_chain rfl
        refine ⟨l', hl'nodup, hl'chain, ?_, ?_⟩
        · rw [hl'head]
          subst l
          cases pre <;> simp [shorter]
        · rw [hl'last]
          subst l
          change (pre ++ x :: post).getLast? =
            (pre ++ x :: middle ++ x :: post).getLast?
          calc
            (pre ++ x :: post).getLast? = (x :: post).getLast? :=
              List.getLast?_append_of_ne_nil pre (by simp)
            _ = ((x :: middle) ++ x :: post).getLast? :=
              (List.getLast?_append_of_ne_nil (x :: middle) (by simp)).symm
            _ = (pre ++ ((x :: middle) ++ x :: post)).getLast? :=
              (List.getLast?_append_of_ne_nil pre (by simp)).symm
            _ = (pre ++ x :: middle ++ x :: post).getLast? := by
              simp [List.cons_append, List.append_assoc]

/-- Every reflexive-transitive relation witness admits a simple list-chain
with the same specified endpoints. -/
theorem exists_nodup_isChain_cons_of_relationReflTransGen
    {a b : α} (h : Relation.ReflTransGen R a b) :
    ∃ l : List α,
      (a :: l).Nodup ∧ (a :: l).IsChain R ∧
        (a :: l).getLast? = some b := by
  obtain ⟨l, hchain, hlast⟩ :=
    List.exists_isChain_cons_of_relationReflTransGen h
  obtain ⟨l', hnodup, hchain', hhead', hlast'⟩ :=
    exists_nodup_isChain_same_ends (a :: l) hchain
  have hl'ne : l' ≠ [] := by
    intro hl'
    subst l'
    simp at hhead'
  obtain ⟨a', rest, rfl⟩ := List.exists_cons_of_ne_nil hl'ne
  have ha' : a' = a := by
    simpa using hhead'
  subst a'
  refine ⟨rest, hnodup, hchain', ?_⟩
  rw [hlast']
  rw [List.getLast?_eq_getLast_of_ne_nil (by simp)]
  exact congrArg some hlast

end List

end Msverify

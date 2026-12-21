import Completion.Changes

/-! Proposition 6.1 for ordinary, unsorted bipartite graphs. -/
noncomputable section
open Finset
open scoped Classical
namespace Ferrers.Bipartite
variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
  [Nonempty A] [Nonempty B] (E : Finset (A × B))

theorem count_deficit (h : Live E) :
    ferrersRatio E ≤ Real.exp (-fraction E) := by
  let f := (Fintype.equivFin B).symm
  obtain ⟨g,ord⟩ := sorted_rows f E
  obtain ⟨c,r⟩ := (live_missingRows g f E).mp h
  have ha : 0 < (Fintype.card A : ℝ) := by positivity
  have hb : 0 < (Fintype.card (Fin (Fintype.card B)) : ℝ) := by
    rw [Fintype.card_fin];positivity
  rw [← graphR_eq g f E,← eta_eq g f E]
  exact graph_bound _ ha hb ord c r

theorem cubic_edit : epsilon E ^ 3 ≤ 64 * fraction E := by
  let f := (Fintype.equivFin B).symm
  obtain ⟨g,ord⟩ := sorted_rows f E
  obtain ⟨D,hd,h⟩ := sort_columns _ ord
  let T := allowed g f D
  have hn : NestedRows T := (nested_missingRows g f T).mp (by simpa [T] using hd)
  rw [← distance_one,← eta_eq g f E]
  refine (pow_le_pow_left₀ (distance_nn (fun _ => one_pos) (fun _ => one_pos) E)
    (distance_le _ _ E T hn) 3).trans ?_
  rw [← edits_fraction g f E T,show missingRows g f T = D from missingRows_allowed g f D,eta]
  have hm : 0 < (Fintype.card A : ℝ) := by positivity
  have hn' : 0 < (Fintype.card (Fin (Fintype.card B)) : ℝ) := by
    rw [Fintype.card_fin]; positivity
  field_simp
  linarith only [h]

theorem stability (h : Live E) :
    ferrersRatio E ≤ Real.exp (-fraction E) ∧
      Real.exp (-fraction E) ≤ Real.exp (-((epsilon E / 4)^3)) := by
  exact ⟨count_deficit E h,Real.exp_le_exp.mpr (neg_le_neg (by linarith only [cubic_edit E]))⟩

variable (t : ℕ)

def staircase := allowed (Equiv.refl _) (Equiv.refl _) (stairs t)

@[simp] theorem staircase_rows :
    missingRows (Equiv.refl _) (Equiv.refl _) (staircase t) = stairs t := missingRows_allowed _ _ _

theorem staircase_live (ht : 0 < t) : Live (staircase t) := by
  rw [live_missingRows (Equiv.refl _) (Equiv.refl _),staircase_rows,Fintype.card_fin]
  exact ⟨(obstruction t ht).1,(obstruction t ht).2.1⟩

/-- The exponent quantifies over all positive constants and all lower powers. -/
theorem sharp_cubic (a c : ℝ) (ha : 0 < a) (ha' : a < 3) (hc : 0 < c) :
    ∃ (t : ℕ) (E : Finset (Fin (4*t) × Fin (4*t))), 0 < t ∧ Live E ∧
      Real.exp (-c * epsilon E ^ a) < ferrersRatio E := by
  obtain ⟨t,ht,_,_,bad⟩ := optimal_exponent a c ha ha' hc
  let E := staircase t
  haveI : NeZero (4*t) := ⟨by omega⟩
  let e := Equiv.refl (Fin (4*t))
  obtain ⟨D,hd,eq⟩ := distance_eq (fun _ => 1) (fun _ => 1) E
  refine ⟨t,E,ht,staircase_live t ht,?_⟩
  have he : missingRows e e E = stairs t := staircase_rows t
  rw [← graphR_eq e e E,he,← distance_one,eq,← edits_fraction e e E D,he,Fintype.card_fin,
    ← sq,Nat.cast_mul,Nat.cast_ofNat]
  exact bad _ ((nested_missingRows e e D).mpr hd)

end Ferrers.Bipartite

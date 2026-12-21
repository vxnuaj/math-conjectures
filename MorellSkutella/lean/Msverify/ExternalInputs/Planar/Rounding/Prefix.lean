/-
Prefix selection, after §5.1 of Traub, Vargas Koch and Zenklusen,
arXiv:2308.02651v1. Start with the last representative of each label.
Move a representative to the current position only for upper overflow.
-/
import Msverify.ExternalInputs.Planar.Rounding.Basic

namespace Msverify.Planar.Rounding

open Finset

variable {J I : Type*} [Fintype J] [LinearOrder J] [Fintype I] [DecidableEq I]
variable {label : J → I} {w : J → ℝ} {d : I → ℝ} {r : I → J} {D : ℝ}

omit [Fintype J] [Fintype I] in
/-- If the interval from the first occurrence of a label to another
occurrence contains a different label, it contains that entire class. -/
theorem span_blocks (hn : NonInterleaving label)
    {S : Finset J} {a j : J} (hS : Prefix S) (hj : j ∈ S)
    (hmax : ∀ k ∈ S, k ≤ j)
    (ha : label a = label j) (hmin : ∀ k, label k = label j → a ≤ k) :
    UpToBlocks label (S \ S.filter (· < a)) (S.filter (fun k => label k = label j)) := by
  intro i
  by_cases hi : i = label j
  · subst i
    left
    intro k hk
    simp [hk, not_lt.mpr (hmin k hk)]
  by_cases hit : ∃ b ∈ S \ S.filter (· < a), label b = i
  · obtain ⟨b, hb, eb⟩ := hit
    have hbs := (mem_sdiff.mp hb).1
    have hne : label a ≠ label b := by rw [ha, eb]; exact Ne.symm hi
    have hab : a < b := by
      have hl : a ≤ b := le_of_not_gt (fun h =>
        (mem_sdiff.mp hb).2 (mem_filter.mpr ⟨hbs, h⟩))
      exact lt_of_le_of_ne hl (fun h => hne (congrArg label h))
    have hbj : b < j := lt_of_le_of_ne (hmax b hbs) (fun h =>
      hi (eb.symm.trans (congrArg label h)))
    right
    left
    intro k hk
    have hak : a ≤ k := by
      apply le_of_not_gt
      intro h
      exact hne ((hn h hab hbj (hk.trans eb.symm) ha).symm.trans (hk.trans eb.symm))
    have hkj : k ≤ j := le_of_not_gt (fun h =>
      hne (hn hab hbj h ha (eb.trans hk.symm)))
    exact ⟨mem_sdiff.mpr ⟨hS hj hkj, fun h => (not_lt.mpr hak) (mem_filter.mp h).2⟩,
      fun h => hi (hk.symm.trans (mem_filter.mp h).2)⟩
  · left
    intro k hk
    exact ⟨fun h => (hit ⟨k, h, hk⟩).elim,
      fun h => (hi (hk.symm.trans (mem_filter.mp h).2)).elim⟩

/-- The prefix error up to `j` equals the error before the first occurrence
of its label plus the contribution of just that label. -/
theorem prefix_identity (hn : NonInterleaving label)
    (hr : ∀ i, label (r i) = i)
    (hm : ∀ i, ∑ k with label k = i, w k = d i)
    {S : Finset J} {a j : J} (hS : Prefix S) (hj : j ∈ S)
    (hmax : ∀ k ∈ S, k ≤ j)
    (ha : label a = label j) (hmin : ∀ k, label k = label j → a ≤ k) :
    ∑ k ∈ S, delta label w d r k =
      ∑ k ∈ S with k < a, delta label w d r k +
      ((∑ k ∈ S with label k = label j, w k) - if r (label j) ∈ S then d (label j) else 0) := by
  have h := sum_sdiff (filter_subset (· < a) S) (f := delta label w d r)
  rw [sum_blocks label _ (sum_class_zero label w d r hr hm)
    (span_blocks hn hS hj hmax ha hmin), sum_class label w d r hr, add_comm] at h
  exact h.symm

/-- A representative qualifies if already processed or last in its class.
The prefix bound must hold simultaneously inside the processed region. -/
def Ready (label : J → I) (w : J → ℝ) (d : I → ℝ) (D : ℝ) (S : Finset J)
    (r : I → J) : Prop :=
  (∀ i, label (r i) = i) ∧
  (∀ i, r i ∈ S ∨ ∀ k, label k = i → k ≤ r i) ∧
  ∀ T ⊆ S, Prefix T → |∑ k ∈ T, delta label w d r k| ≤ D / 2

omit [Fintype I] [Fintype J] [DecidableEq I] in
private theorem extend {s : Finset J} {j : J}
    (hlt : ∀ k ∈ s, k < j)
    (hr : ∀ i, label (r i) = i)
    (hl : ∀ i, r i ∈ insert j s ∨ ∀ k, label k = i → k ≤ r i)
    (hold : ∀ T ⊆ s, Prefix T → |∑ k ∈ T, delta label w d r k| ≤ D / 2)
    (hnew : |∑ k ∈ insert j s, delta label w d r k| ≤ D / 2) :
    Ready label w d D (insert j s) r := by
  refine ⟨hr, hl, ?_⟩
  intro T hT hpre
  by_cases hj : j ∈ T
  · have e : T = insert j s := Subset.antisymm hT
      (insert_subset hj (fun _ hk => hpre hj (hlt _ hk).le))
    rw [e]
    exact hnew
  · apply hold T _ hpre
    intro k hk
    exact (mem_insert.mp (hT hk)).resolve_left (fun he => hj (he ▸ hk))

private theorem ready_step
    (hn : NonInterleaving label) (hw : ∀ j, 0 ≤ w j)
    (hm : ∀ i, ∑ k with label k = i, w k = d i)
    (hd : ∀ i, d i ≤ D)
    {s : Finset J} {j : J} (hS : Prefix (insert j s)) (hs : Prefix s)
    (hlt : ∀ k ∈ s, k < j) (h : Ready label w d D s r) :
    ∃ r', Ready label w d D (insert j s) r' := by
  let S := insert j s
  let i := label j
  have hjs : j ∉ s := fun h => lt_irrefl _ (hlt j h)
  have hj : j ∈ S := mem_insert_self _ _
  have hmax : ∀ k ∈ S, k ≤ j := by
    intro k hk
    rcases mem_insert.mp hk with e | hs'
    · exact e.le
    · exact (hlt _ hs').le
  let C := univ.filter fun k => label k = i
  have hC : C.Nonempty := ⟨j, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  let a := C.min' hC
  have ha : label a = i := (mem_filter.mp (C.min'_mem hC)).2
  have hmin : ∀ k, label k = i → a ≤ k :=
    fun k e => C.min'_le _ (mem_filter.mpr ⟨mem_univ _, e⟩)
  obtain ⟨hr, hl, hold⟩ := h
  have hprev := abs_le.mp (hold s (Subset.refl _) hs)
  have hbefore := abs_le.mp (hold (S.filter (· < a)) (by
    intro k hk
    obtain ⟨hkS, hka⟩ := mem_filter.mp hk
    exact (mem_insert.mp hkS).resolve_left (lt_of_lt_of_le hka (hmin j rfl)).ne)
    (by
      intro x y hy he
      obtain ⟨hyS, hya⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨hS hyS he, lt_of_le_of_lt he hya⟩))
  have eqn := prefix_identity hn hr hm hS hj hmax ha hmin
  have hmass : (∑ k ∈ S with label k = i, w k) ≤ d i := by
    rw [← hm i]
    exact sum_le_sum_of_subset_of_nonneg
      (filter_subset_filter _ (subset_univ _)) (fun k _ _ => hw k)
  have lower : -(D / 2) ≤ ∑ k ∈ S, delta label w d r k := by
    by_cases e : r i = j
    · have last : ∀ k, label k = i → k ≤ r i :=
        (hl i).resolve_left (by rw [e]; exact hjs)
      have allS : S.filter (fun k => label k = i) = C := by
        ext k
        simp only [C, mem_filter, mem_univ, true_and]
        exact ⟨And.right, fun ek => ⟨hS hj ((last k ek).trans_eq e), ek⟩⟩
      have full : (∑ k ∈ S with label k = i, w k) = d i := by
        rw [allS]; exact hm i
      have hin : r i ∈ S := e.symm ▸ hj
      rw [eqn, if_pos hin, full, sub_self, add_zero]
      exact hbefore.1
    · rw [show S = insert j s from rfl, sum_insert hjs]
      unfold delta at hprev ⊢
      rw [if_neg e, sub_zero]
      exact le_add_of_nonneg_of_le (hw j) hprev.1
  by_cases upper : ∑ k ∈ S, delta label w d r k ≤ D / 2
  · exact ⟨r, extend hlt hr
      (fun t => (hl t).imp_left (mem_insert_of_mem ·)) hold
      (abs_le.mpr ⟨lower, upper⟩)⟩
  have hout : r i ∉ S := by
    intro hin
    apply upper
    rw [eqn, if_pos hin]
    exact (add_le_of_nonpos_right (sub_nonpos.mpr hmass)).trans hbefore.2
  let r' := fun t => if t = i then j else r t
  have her : ∀ t, label (r' t) = t := by
    intro t
    by_cases ht : t = i
    · subst t; simp [r', i]
    · simp [r', ht, hr]
  have hel : ∀ t, r' t ∈ S ∨ ∀ k, label k = t → k ≤ r' t := by
    intro t
    by_cases ht : t = i
    · left; simpa [r', ht] using hj
    · simp only [r', if_neg ht]
      exact (hl t).imp_left (mem_insert_of_mem ·)
  have same : ∀ T ⊆ s, ∑ k ∈ T, delta label w d r' k = ∑ k ∈ T, delta label w d r k := by
    intro T hT
    apply sum_congr rfl
    intro k hk
    by_cases ek : label k = i
    · have ene : r i ≠ k := fun e => hout (e.symm ▸ mem_insert_of_mem (hT hk))
      simp [delta, r', ek, (hlt k (hT hk)).ne', ene]
    · simp [delta, r', ek]
  refine ⟨r', extend hlt her hel (fun T hT hP => by rw [same T hT]; exact hold T hT hP) ?_⟩
  have e : r i ≠ j := fun e => hout (e.symm ▸ hj)
  have hwle : w j ≤ d i := by
    rw [← hm i]
    exact single_le_sum (f := w) (fun k _ => hw k) (mem_filter.mpr ⟨mem_univ j, rfl⟩)
  rw [show S = insert j s from rfl, sum_insert hjs] at upper
  rw [sum_insert hjs, same s (Subset.refl _)]
  have oldj : delta label w d r j = w j := by simp [delta, show r (label j) ≠ j from e]
  have newj : delta label w d r' j = w j - d i := by simp [delta, r', i]
  rw [oldj] at upper
  rw [newj, abs_le]
  constructor
  · linarith only [upper, hd i]
  · linarith only [hwle, hprev.2]

omit [Fintype I] in
private theorem last_section
    (hp : ∀ i, 0 < d i)
    (hm : ∀ i, ∑ k with label k = i, w k = d i) :
    ∃ r : I → J, (∀ i, label (r i) = i) ∧ ∀ i k, label k = i → k ≤ r i := by
  let C := fun i => univ.filter (fun k => label k = i)
  have ne (i : I) : (C i).Nonempty := by
    by_contra hempty
    have h : C i = ∅ := not_nonempty_iff_eq_empty.mp hempty
    have he : ∑ k ∈ C i, w k = d i := hm i
    rw [h, sum_empty] at he
    exact (hp i).ne he
  refine ⟨fun i => (C i).max' (ne i), fun i => ?_, fun i k e => ?_⟩
  · exact (mem_filter.mp ((C i).max'_mem (ne i))).2
  · exact (C i).le_max' k (mem_filter.mpr ⟨mem_univ _, e⟩)

/-- Real positive class masses, nonnegative position weights.
The existence conclusion of Theorem 5.1 for any nonnegative common cap. -/
theorem exists_prefix
    (hn : NonInterleaving label) (hw : ∀ j, 0 ≤ w j)
    (hp : ∀ i, 0 < d i) (hm : ∀ i, ∑ k with label k = i, w k = d i)
    (hD : 0 ≤ D) (hd : ∀ i, d i ≤ D) :
    ∃ r : I → J, (∀ i, label (r i) = i) ∧
      ∀ T, Prefix T → |∑ k ∈ T, delta label w d r k| ≤ D / 2 := by
  have aux (S : Finset J) : Prefix S → ∃ r, Ready label w d D S r := by
    induction S using Finset.induction_on_max with
    | empty =>
      intro _
      obtain ⟨r, hr, hl⟩ := last_section hp hm
      refine ⟨r, hr, fun i => Or.inr (hl i), fun T hT _ => ?_⟩
      rw [subset_empty.mp hT, sum_empty, abs_zero]
      exact div_nonneg hD (by norm_num)
    | insert j s hlt ih =>
      intro hS
      have hs : Prefix s := by
        intro x y hy he
        have hx := hS (mem_insert_of_mem hy) he
        exact (mem_insert.mp hx).resolve_left (lt_of_le_of_lt he (hlt y hy)).ne
      obtain ⟨r, hr⟩ := ih hs
      exact ready_step hn hw hm hd hS hs hlt hr
  obtain ⟨r, hr, _, hpre⟩ := aux univ (fun _ _ _ _ => mem_univ _)
  exact ⟨r, hr, fun T => hpre T (subset_univ T)⟩

end Msverify.Planar.Rounding

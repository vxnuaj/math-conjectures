/-
# CertificateAlgebra.lean — semantic algebra behind the Q1 frames

The paper proof describes nonnegative Farkas multipliers.  For formal
verification it is cleaner to prove the equivalent inequalities directly.
All masses in this file are normalized by the carrier unit `c`.

For one positive entry:

* an A entry has total mass strictly larger than `target + α`;
* a B entry satisfies `m₁₂/(1+β) + m₃ > target`;
* the two grouped box bounds are `m₁₂ ≤ 2+α+β` and `m₃ ≤ 1`.

The ordinary enhanced score of an exit-free run is strictly smaller than
its total mass whenever the group-3 PRE budget is at most one.  The open
PC1(d) score is strictly smaller than `total + β * group3`.  These are
the exact semantic forms of Q1-15, Q1-21, and the entry part of Q1-21a.
-/
import Msverify.K3.Q1.RunAlgebra

namespace Msverify.K3.Q1

/-- The five positive entry types allowed by the exact Q1 model. -/
inductive EntryKind
  | a1 | a2 | a3 | b1 | b2
  deriving DecidableEq, Repr

namespace EntryKind

def target : EntryKind → ℕ
  | a1 | b1 => 1
  | a2 | b2 => 2
  | a3 => 3

def isAnchor : EntryKind → Bool
  | a1 | a2 | a3 => true
  | b1 | b2 => false

def isFerry : EntryKind → Bool
  | a1 | a2 | a3 => false
  | b1 | b2 => true

def isTargetTwoFerry : EntryKind → Bool
  | b2 => true
  | _ => false

def isTargetThreeAnchor : EntryKind → Bool
  | a3 => true
  | _ => false

noncomputable def baseContribution
    (p : Parameters) (k : EntryKind) : ℝ :=
  k.target +
    (if k.isAnchor then p.alpha else 0) +
    (if k.isTargetTwoFerry then p.beta else 0)

noncomputable def featureContribution
    (p : Parameters) (k : EntryKind) : ℝ :=
  (if k.isFerry then 1 else 0) +
    (if k.isTargetThreeAnchor then 1 - p.beta else 0)

end EntryKind

/-- One normalized positive entry of the grouped two-ledger relaxation. -/
structure GroupedEntry (p : Parameters) where
  kind : EntryKind
  mass12 : ℝ
  mass3 : ℝ
  mass12_nonneg : 0 ≤ mass12
  mass3_nonneg : 0 ≤ mass3
  mass12_box : mass12 ≤ 2 + p.alpha + p.beta
  mass3_box : mass3 ≤ 1
  entry_row :
    if kind.isAnchor then
      (kind.target : ℝ) + p.alpha < mass12 + mass3
    else
      (kind.target : ℝ) <
        mass12 / (1 + p.beta) + mass3

namespace GroupedEntry

variable {p : Parameters} (e : GroupedEntry p)

noncomputable def totalMass : ℝ := e.mass12 + e.mass3

theorem denominator_pos (p : Parameters) : 0 < 1 + p.beta := by
  linarith [p.beta_pos]

/-- The per-entry base score is strictly below total mass.  For B2 this
uses its local group-3 box exactly once. -/
theorem baseContribution_lt_total :
    e.kind.baseContribution p < e.totalMass := by
  cases hkind : e.kind with
  | a1 =>
      simpa [EntryKind.baseContribution, EntryKind.isAnchor,
        EntryKind.isTargetTwoFerry, EntryKind.target, totalMass,
        hkind] using e.entry_row
  | a2 =>
      simpa [EntryKind.baseContribution, EntryKind.isAnchor,
        EntryKind.isTargetTwoFerry, EntryKind.target, totalMass,
        hkind] using e.entry_row
  | a3 =>
      simpa [EntryKind.baseContribution, EntryKind.isAnchor,
        EntryKind.isTargetTwoFerry, EntryKind.target, totalMass,
        hkind] using e.entry_row
  | b1 =>
      have hrow :
          (1 : ℝ) < e.mass12 / (1 + p.beta) + e.mass3 := by
        simpa [EntryKind.isAnchor, EntryKind.target, hkind] using
          e.entry_row
      have hfraction : e.mass12 / (1 + p.beta) ≤ e.mass12 := by
        have hdenom : 1 ≤ 1 + p.beta := by linarith [p.beta_pos]
        exact (div_le_iff₀ (denominator_pos p)).2
          (by nlinarith [e.mass12_nonneg])
      have htotal :
          e.mass12 / (1 + p.beta) + e.mass3 ≤
            e.mass12 + e.mass3 := by
        linarith
      simpa [EntryKind.baseContribution, EntryKind.isAnchor,
        EntryKind.isTargetTwoFerry, EntryKind.target, totalMass,
        hkind] using hrow.trans_le htotal
  | b2 =>
      have hrow :
          (2 : ℝ) < e.mass12 / (1 + p.beta) + e.mass3 := by
        simpa [EntryKind.isAnchor, EntryKind.target, hkind] using
          e.entry_row
      have hrewrite :
          e.mass12 / (1 + p.beta) + e.mass3 =
            (e.mass12 + (1 + p.beta) * e.mass3) /
              (1 + p.beta) := by
        field_simp [ne_of_gt (denominator_pos p)]
      have hscaled :
          2 * (1 + p.beta) <
            e.mass12 + (1 + p.beta) * e.mass3 := by
        rw [hrewrite] at hrow
        exact (lt_div_iff₀ (denominator_pos p)).mp hrow
      simpa [EntryKind.baseContribution, EntryKind.isAnchor,
        EntryKind.isTargetTwoFerry, EntryKind.target, totalMass,
        hkind] using
          (show 2 + p.beta < e.mass12 + e.mass3 by
            nlinarith [e.mass3_box, p.beta_pos])

/-- Per-entry inequality used by the open group-3 thread:
`base + β feature < total + β m₃`. -/
theorem base_add_feature_lt_total_add_third :
    e.kind.baseContribution p +
        p.beta * e.kind.featureContribution p <
      e.totalMass + p.beta * e.mass3 := by
  cases hkind : e.kind with
  | a1 =>
      have hbase := e.baseContribution_lt_total
      simp [hkind] at hbase
      have hnonneg : 0 ≤ p.beta * e.mass3 :=
        mul_nonneg p.beta_nonneg e.mass3_nonneg
      simp [EntryKind.featureContribution, EntryKind.isFerry,
        EntryKind.isTargetThreeAnchor]
      linarith
  | a2 =>
      have hbase := e.baseContribution_lt_total
      simp [hkind] at hbase
      have hnonneg : 0 ≤ p.beta * e.mass3 :=
        mul_nonneg p.beta_nonneg e.mass3_nonneg
      simp [EntryKind.featureContribution, EntryKind.isFerry,
        EntryKind.isTargetThreeAnchor]
      linarith
  | a3 =>
      have hrow :
          3 + p.alpha < e.mass12 + e.mass3 := by
        simpa [EntryKind.isAnchor, EntryKind.target, hkind] using
          e.entry_row
      have hthird : 1 - p.beta < e.mass3 := by
        nlinarith [e.mass12_box]
      have hproduct :
          p.beta * (1 - p.beta) < p.beta * e.mass3 :=
        mul_lt_mul_of_pos_left hthird p.beta_pos
      simp [EntryKind.baseContribution, EntryKind.featureContribution,
        EntryKind.isAnchor, EntryKind.isTargetTwoFerry,
        EntryKind.isFerry, EntryKind.isTargetThreeAnchor,
        EntryKind.target, totalMass, hkind]
      linarith
  | b1 =>
      have hrow :
          (1 : ℝ) < e.mass12 / (1 + p.beta) + e.mass3 := by
        simpa [EntryKind.isAnchor, EntryKind.target, hkind] using
          e.entry_row
      have hrewrite :
          e.mass12 / (1 + p.beta) + e.mass3 =
            (e.mass12 + (1 + p.beta) * e.mass3) /
              (1 + p.beta) := by
        field_simp [ne_of_gt (denominator_pos p)]
      have hscaled :
          1 + p.beta <
            e.mass12 + (1 + p.beta) * e.mass3 := by
        rw [hrewrite] at hrow
        have := (lt_div_iff₀ (denominator_pos p)).mp hrow
        simpa using this
      simp [EntryKind.baseContribution, EntryKind.featureContribution,
        EntryKind.isAnchor, EntryKind.isTargetTwoFerry,
        EntryKind.isFerry, EntryKind.isTargetThreeAnchor,
        EntryKind.target, totalMass, hkind]
      nlinarith
  | b2 =>
      have hrow :
          (2 : ℝ) < e.mass12 / (1 + p.beta) + e.mass3 := by
        simpa [EntryKind.isAnchor, EntryKind.target, hkind] using
          e.entry_row
      have hrewrite :
          e.mass12 / (1 + p.beta) + e.mass3 =
            (e.mass12 + (1 + p.beta) * e.mass3) /
              (1 + p.beta) := by
        field_simp [ne_of_gt (denominator_pos p)]
      have hscaled :
          2 * (1 + p.beta) <
            e.mass12 + (1 + p.beta) * e.mass3 := by
        rw [hrewrite] at hrow
        exact (lt_div_iff₀ (denominator_pos p)).mp hrow
      simp [EntryKind.baseContribution, EntryKind.featureContribution,
        EntryKind.isAnchor, EntryKind.isTargetTwoFerry,
        EntryKind.isFerry, EntryKind.isTargetThreeAnchor,
        EntryKind.target, totalMass, hkind]
      nlinarith

end GroupedEntry

namespace GroupedRun

/-- Counts extracted from an actual list of positive entries. -/
def counts {p : Parameters} (entries : List (GroupedEntry p)) : RunCounts where
  a1 := (entries.map GroupedEntry.kind).count EntryKind.a1
  a2 := (entries.map GroupedEntry.kind).count EntryKind.a2
  a3 := (entries.map GroupedEntry.kind).count EntryKind.a3
  b1 := (entries.map GroupedEntry.kind).count EntryKind.b1
  b2 := (entries.map GroupedEntry.kind).count EntryKind.b2

noncomputable def totalMass {p : Parameters}
    (entries : List (GroupedEntry p)) : ℝ :=
  (entries.map GroupedEntry.totalMass).sum

noncomputable def thirdMass {p : Parameters}
    (entries : List (GroupedEntry p)) : ℝ :=
  (entries.map GroupedEntry.mass3).sum

private theorem sum_base_eq {p : Parameters}
    (entries : List (GroupedEntry p)) :
    (entries.map (fun e => e.kind.baseContribution p)).sum =
      (counts entries).baseScore p := by
  induction entries with
  | nil =>
      simp [counts, RunCounts.baseScore, RunCounts.target,
        RunCounts.anchors, RunCounts.targetTwoFerries]
  | cons e entries ih =>
      cases hkind : e.kind <;>
        simp [counts, RunCounts.baseScore, RunCounts.target,
          RunCounts.anchors, RunCounts.targetTwoFerries,
          EntryKind.baseContribution, EntryKind.target,
          EntryKind.isAnchor, EntryKind.isTargetTwoFerry,
          hkind] at ih ⊢ <;>
        linarith

private theorem sum_feature_eq {p : Parameters}
    (entries : List (GroupedEntry p)) :
    (entries.map (fun e => e.kind.featureContribution p)).sum =
      (counts entries).feature p := by
  induction entries with
  | nil =>
      simp [counts, RunCounts.feature, RunCounts.ferries,
        RunCounts.targetThreeAnchors]
  | cons e entries ih =>
      cases hkind : e.kind <;>
        simp [counts, RunCounts.feature, RunCounts.ferries,
          RunCounts.targetThreeAnchors,
          EntryKind.featureContribution, EntryKind.isFerry,
          EntryKind.isTargetThreeAnchor, hkind] at ih ⊢ <;>
        linarith

theorem counts_target_pos {p : Parameters}
    {entries : List (GroupedEntry p)} (hne : entries ≠ []) :
    0 < (counts entries).target := by
  obtain ⟨first, rest, rfl⟩ := List.exists_cons_of_ne_nil hne
  cases hkind : first.kind <;>
    simp [counts, RunCounts.target, hkind] <;>
    omega

theorem thirdMass_nonneg {p : Parameters}
    (entries : List (GroupedEntry p)) :
    0 ≤ thirdMass entries := by
  induction entries with
  | nil => simp [thirdMass]
  | cons e entries ih =>
      simp [thirdMass]
      exact add_nonneg e.mass3_nonneg ih

private theorem baseScore_lt_totalMass {p : Parameters}
    {entries : List (GroupedEntry p)} (hne : entries ≠ []) :
    (counts entries).baseScore p < totalMass entries := by
  rw [← sum_base_eq]
  unfold totalMass
  apply List.sum_lt_sum
  · intro i hi
    exact i.baseContribution_lt_total.le
  · obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil entries hne
    exact ⟨e, he, e.baseContribution_lt_total⟩

/-- The open PC1(d) score is controlled without a per-run group-3
budget.  The positive `β m₃` term is closed only at the terminal side. -/
theorem openScore_lt_total_add_third {p : Parameters}
    {entries : List (GroupedEntry p)} (hne : entries ≠ []) :
    (counts entries).openScore p <
      totalMass entries + p.beta * thirdMass entries := by
  have hsum :
      (entries.map (fun e =>
        e.kind.baseContribution p +
          p.beta * e.kind.featureContribution p)).sum <
        (entries.map (fun e =>
          e.totalMass + p.beta * e.mass3)).sum := by
    apply List.sum_lt_sum
    · intro e he
      exact e.base_add_feature_lt_total_add_third.le
    · obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil entries hne
      exact ⟨e, he, e.base_add_feature_lt_total_add_third⟩
  rw [List.sum_map_add, List.sum_map_add] at hsum
  simp_rw [List.sum_map_mul_left] at hsum
  rw [sum_base_eq, sum_feature_eq] at hsum
  unfold RunCounts.openScore totalMass thirdMass
  exact hsum

/-- Q1-15/Q1-21: the enhanced ordinary run score is strictly below
actual total entering mass whenever PRE gives the unit group-3 budget. -/
theorem ordinaryScore_lt_totalMass {p : Parameters}
    {entries : List (GroupedEntry p)}
    (hne : entries ≠ [])
    (hthird : thirdMass entries ≤ 1) :
    (counts entries).ordinaryScore p < totalMass entries := by
  by_cases hfeature :
      (counts entries).feature p ≤ 1
  · have hbase := baseScore_lt_totalMass hne
    unfold RunCounts.ordinaryScore
    rw [max_eq_right]
    · simpa using hbase
    · linarith
  · have hopen := openScore_lt_total_add_third hne
    have hfeature' : 1 < (counts entries).feature p :=
      lt_of_not_ge hfeature
    unfold RunCounts.openScore at hopen
    unfold RunCounts.ordinaryScore
    rw [max_eq_left (by linarith)]
    nlinarith [p.beta_pos]

end GroupedRun

end Msverify.K3.Q1

/-
# RunAlgebra.lean — exact local algebra for Q1

This file formalizes the local run statistics used by both S2X-q1 and
PC1(d).  It deliberately proves the bounds from the five possible
positive entry kinds

  A1, A2, A3, B1, B2

rather than treating the finite Python enumeration as a proof.
-/
import Mathlib

namespace Msverify.K3.Q1

/-- Normalized Q1 parameters:
`α = ρ₁/c`, `β = ρ₂/c`, with `0 < β ≤ α < 1`. -/
structure Parameters where
  alpha : ℝ
  beta : ℝ
  beta_pos : 0 < beta
  beta_le_alpha : beta ≤ alpha
  alpha_lt_one : alpha < 1

namespace Parameters

variable (p : Parameters)

noncomputable def mu : ℝ := min p.alpha (2 * p.beta)

noncomputable def C : ℝ := 3 + p.alpha + p.beta

theorem alpha_pos : 0 < p.alpha :=
  p.beta_pos.trans_le p.beta_le_alpha

theorem beta_lt_one : p.beta < 1 :=
  p.beta_le_alpha.trans_lt p.alpha_lt_one

theorem beta_nonneg : 0 ≤ p.beta := p.beta_pos.le

theorem alpha_nonneg : 0 ≤ p.alpha := p.alpha_pos.le

theorem one_sub_beta_pos : 0 < 1 - p.beta := by
  linarith [p.beta_lt_one]

theorem beta_le_mu : p.beta ≤ p.mu := by
  unfold mu
  exact le_min p.beta_le_alpha (by linarith [p.beta_pos])

theorem mu_le_alpha : p.mu ≤ p.alpha := by
  exact min_le_left _ _

theorem mu_le_two_beta : p.mu ≤ 2 * p.beta := by
  exact min_le_right _ _

theorem mu_pos : 0 < p.mu :=
  p.beta_pos.trans_le p.beta_le_mu

theorem C_lt_five : p.C < 5 := by
  unfold C
  linarith [p.alpha_lt_one, p.beta_lt_one]

end Parameters

/-- Multiplicities of the five allowed positive entry kinds in one
exit-free Q1 run.  Target-three branch B is intentionally absent. -/
structure RunCounts where
  a1 : ℕ
  a2 : ℕ
  a3 : ℕ
  b1 : ℕ
  b2 : ℕ

namespace RunCounts

variable (R : RunCounts)

def target : ℕ :=
  R.a1 + 2 * R.a2 + 3 * R.a3 + R.b1 + 2 * R.b2

def anchors : ℕ := R.a1 + R.a2 + R.a3

def ferries : ℕ := R.b1 + R.b2

def targetThreeAnchors : ℕ := R.a3

def targetTwoFerries : ℕ := R.b2

theorem b2_le_ferries : R.targetTwoFerries ≤ R.ferries := by
  unfold targetTwoFerries ferries
  omega

theorem anchors_eq_zero_iff :
    R.anchors = 0 ↔ R.a1 = 0 ∧ R.a2 = 0 ∧ R.a3 = 0 := by
  unfold anchors
  omega

theorem target_eq_ferries_add_b2 (hA : R.anchors = 0) :
    R.target = R.ferries + R.targetTwoFerries := by
  obtain ⟨ha1, ha2, ha3⟩ := R.anchors_eq_zero_iff.mp hA
  simp [target, ferries, targetTwoFerries, ha1, ha2, ha3]
  omega

theorem one_le_ferries_of_anchor_free_target_pos
    (hA : R.anchors = 0) (hT : 0 < R.target) :
    1 ≤ R.ferries := by
  rw [R.target_eq_ferries_add_b2 hA] at hT
  exact Nat.one_le_iff_ne_zero.mpr fun hzero => by
    have hb2 : R.targetTwoFerries = 0 := by
      have := R.b2_le_ferries
      omega
    omega

theorem b2_add_ferries_sub_one
    (hA : R.anchors = 0) (hT : 0 < R.target) :
    R.targetTwoFerries + (R.ferries - 1) = R.target - 1 := by
  have hF := R.one_le_ferries_of_anchor_free_target_pos hA hT
  have hEq := R.target_eq_ferries_add_b2 hA
  omega

theorem b2_add_ferries
    (hA : R.anchors = 0) :
    R.targetTwoFerries + R.ferries = R.target := by
  rw [R.target_eq_ferries_add_b2 hA]
  omega

/-- The feature `F + (1-β)N₃` appearing in both Q1 scores. -/
noncomputable def feature (p : Parameters) : ℝ :=
  R.ferries + (1 - p.beta) * R.targetThreeAnchors

/-- Score before the profitable local run block. -/
noncomputable def baseScore (p : Parameters) : ℝ :=
  R.target + p.alpha * R.anchors +
    p.beta * R.targetTwoFerries

/-- Enhanced ordinary run score
`q = base + β max(feature - 1, 0)`. -/
noncomputable def ordinaryScore (p : Parameters) : ℝ :=
  R.baseScore p + p.beta * max (R.feature p - 1) 0

/-- Open terminal-thread score `r = base + β feature`. -/
noncomputable def openScore (p : Parameters) : ℝ :=
  R.baseScore p + p.beta * R.feature p

theorem feature_nonneg (p : Parameters) : 0 ≤ R.feature p := by
  unfold feature
  have hF : 0 ≤ (R.ferries : ℝ) := by positivity
  have hN : 0 ≤ (R.targetThreeAnchors : ℝ) := by positivity
  have hOne : 0 ≤ 1 - p.beta := p.one_sub_beta_pos.le
  positivity

theorem target_le_baseScore (p : Parameters) :
    (R.target : ℝ) ≤ R.baseScore p := by
  unfold baseScore
  have hA : 0 ≤ p.alpha * (R.anchors : ℝ) := mul_nonneg p.alpha_nonneg (by positivity)
  have hB : 0 ≤ p.beta * (R.targetTwoFerries : ℝ) :=
    mul_nonneg p.beta_nonneg (by positivity)
  nlinarith

theorem baseScore_le_ordinaryScore (p : Parameters) :
    R.baseScore p ≤ R.ordinaryScore p := by
  unfold ordinaryScore
  have : 0 ≤ p.beta * max (R.feature p - 1) 0 :=
    mul_nonneg p.beta_nonneg (le_max_right _ _)
  nlinarith

theorem target_le_ordinaryScore (p : Parameters) :
    (R.target : ℝ) ≤ R.ordinaryScore p :=
  (R.target_le_baseScore p).trans (R.baseScore_le_ordinaryScore p)

theorem target_le_openScore (p : Parameters) :
    (R.target : ℝ) ≤ R.openScore p := by
  unfold openScore
  have hbase := R.target_le_baseScore p
  have hfeature : 0 ≤ p.beta * R.feature p :=
    mul_nonneg p.beta_nonneg (R.feature_nonneg p)
  linarith

theorem one_le_anchors_of_ne_zero (hA : R.anchors ≠ 0) :
    1 ≤ R.anchors :=
  Nat.one_le_iff_ne_zero.mpr hA

theorem alpha_credit_le_baseScore_sub_target
    (p : Parameters) (hA : R.anchors ≠ 0) :
    (R.target : ℝ) + p.alpha ≤ R.baseScore p := by
  unfold baseScore
  have hAnchors : (1 : ℝ) ≤ R.anchors := by
    exact_mod_cast R.one_le_anchors_of_ne_zero hA
  have hB : 0 ≤ p.beta * (R.targetTwoFerries : ℝ) :=
    mul_nonneg p.beta_nonneg (by positivity)
  nlinarith [p.alpha_nonneg]

theorem alpha_credit_le_ordinaryScore
    (p : Parameters) (hA : R.anchors ≠ 0) :
    (R.target : ℝ) + p.alpha ≤ R.ordinaryScore p :=
  (R.alpha_credit_le_baseScore_sub_target p hA).trans
    (R.baseScore_le_ordinaryScore p)

private theorem max_feature_sub_one_of_anchor_free
    (p : Parameters) (hA : R.anchors = 0)
    (hT : 0 < R.target) :
    max (R.feature p - 1) 0 = (R.ferries - 1 : ℕ) := by
  have hF := R.one_le_ferries_of_anchor_free_target_pos hA hT
  obtain ⟨ha1, ha2, ha3⟩ := R.anchors_eq_zero_iff.mp hA
  have hFeature : R.feature p = R.ferries := by
    simp [feature, targetThreeAnchors, ha3]
  rw [hFeature]
  have hCast : ((R.ferries - 1 : ℕ) : ℝ) = (R.ferries : ℝ) - 1 := by
    rw [Nat.cast_sub hF]
    norm_num
  rw [hCast]
  exact max_eq_left (by exact_mod_cast Nat.zero_le (R.ferries - 1))

theorem ordinaryScore_anchor_free
    (p : Parameters) (hA : R.anchors = 0)
    (hT : 0 < R.target) :
    R.ordinaryScore p =
      R.target + p.beta * (R.target - 1 : ℕ) := by
  have hAdjust := R.b2_add_ferries_sub_one hA hT
  have hAdjustR :
      (R.targetTwoFerries : ℝ) + (R.ferries - 1 : ℕ) =
        (R.target - 1 : ℕ) := by
    exact_mod_cast hAdjust
  have hMax := R.max_feature_sub_one_of_anchor_free p hA hT
  unfold ordinaryScore baseScore
  rw [hA, hMax]
  norm_num
  rw [← hAdjustR]
  ring

theorem openScore_anchor_free
    (p : Parameters) (hA : R.anchors = 0) :
    R.openScore p = R.target + p.beta * R.target := by
  obtain ⟨ha1, ha2, ha3⟩ := R.anchors_eq_zero_iff.mp hA
  have hFeature : R.feature p = R.ferries := by
    simp [feature, targetThreeAnchors, ha3]
  have hAdjust := R.b2_add_ferries hA
  have hAdjustR :
      (R.targetTwoFerries : ℝ) + R.ferries = R.target := by
    exact_mod_cast hAdjust
  unfold openScore baseScore
  rw [hA, hFeature]
  norm_num
  rw [← hAdjustR]
  ring

/-- Q1-16, target one: the ordinary score is at least one. -/
theorem ordinaryScore_ge_one
    (p : Parameters) (hT : R.target = 1) :
    1 ≤ R.ordinaryScore p := by
  have := R.target_le_ordinaryScore p
  norm_num [hT] at this ⊢
  exact this

/-- Q1-16, target two: the ordinary score is at least `2+β`. -/
theorem ordinaryScore_ge_two_add_beta
    (p : Parameters) (hT : R.target = 2) :
    2 + p.beta ≤ R.ordinaryScore p := by
  by_cases hA : R.anchors = 0
  · rw [R.ordinaryScore_anchor_free p hA (by omega), hT]
    norm_num
  · have hcredit := R.alpha_credit_le_ordinaryScore p hA
    rw [hT] at hcredit
    norm_num at hcredit
    linarith [p.beta_le_alpha]

/-- Q1-16, target three: the ordinary score is at least `3+μ`. -/
theorem ordinaryScore_ge_three_add_mu
    (p : Parameters) (hT : R.target = 3) :
    3 + p.mu ≤ R.ordinaryScore p := by
  by_cases hA : R.anchors = 0
  · rw [R.ordinaryScore_anchor_free p hA (by omega), hT]
    norm_num
    linarith [p.mu_le_two_beta]
  · have hcredit := R.alpha_credit_le_ordinaryScore p hA
    rw [hT] at hcredit
    norm_num at hcredit
    linarith [p.mu_le_alpha]

/-- Q1-16: a run with target at least four has score strictly above
`C`; hence every noncertifying run has target at most three. -/
theorem C_lt_ordinaryScore_of_four_le_target
    (p : Parameters) (hT : 4 ≤ R.target) :
    p.C < R.ordinaryScore p := by
  by_cases hFive : 5 ≤ R.target
  · have hscore := R.target_le_ordinaryScore p
    have hcast : (5 : ℝ) ≤ R.target := by exact_mod_cast hFive
    linarith [p.C_lt_five]
  · have hEq : R.target = 4 := by omega
    by_cases hA : R.anchors = 0
    · rw [R.ordinaryScore_anchor_free p hA (by omega), hEq]
      norm_num
      unfold Parameters.C
      linarith [p.alpha_lt_one, p.beta_pos]
    · have hcredit := R.alpha_credit_le_ordinaryScore p hA
      rw [hEq] at hcredit
      norm_num at hcredit
      unfold Parameters.C
      linarith [p.beta_lt_one]

theorem target_le_three_of_ordinaryScore_le_C
    (p : Parameters) (hscore : R.ordinaryScore p ≤ p.C) :
    R.target ≤ 3 := by
  by_contra h
  have hfour : 4 ≤ R.target := by omega
  exact (not_lt_of_ge hscore) (R.C_lt_ordinaryScore_of_four_le_target p hfour)

/-- Q1-21a, open target one: `r ≥ 1+β`. -/
theorem openScore_ge_one_add_beta
    (p : Parameters) (hT : R.target = 1) :
    1 + p.beta ≤ R.openScore p := by
  by_cases hA : R.anchors = 0
  · rw [R.openScore_anchor_free p hA, hT]
    norm_num
  · have hcredit := R.alpha_credit_le_baseScore_sub_target p hA
    have hfeature : 0 ≤ p.beta * R.feature p :=
      mul_nonneg p.beta_nonneg (R.feature_nonneg p)
    unfold openScore
    rw [hT] at hcredit
    norm_num at hcredit
    linarith [p.beta_le_alpha]

/-- Q1-21a, open target two: `r ≥ 2+μ`. -/
theorem openScore_ge_two_add_mu
    (p : Parameters) (hT : R.target = 2) :
    2 + p.mu ≤ R.openScore p := by
  by_cases hA : R.anchors = 0
  · rw [R.openScore_anchor_free p hA, hT]
    norm_num
    linarith [p.mu_le_two_beta]
  · have hcredit := R.alpha_credit_le_baseScore_sub_target p hA
    have hfeature : 0 ≤ p.beta * R.feature p :=
      mul_nonneg p.beta_nonneg (R.feature_nonneg p)
    unfold openScore
    rw [hT] at hcredit
    norm_num at hcredit
    linarith [p.mu_le_alpha]

private theorem feature_pos_of_target_three_anchor
    (p : Parameters) (hT : R.target = 3)
    (hA : R.anchors = 1) :
    0 < R.feature p := by
  by_cases hF : R.ferries = 0
  · have ha3 : R.a3 = 1 := by
      simp [target, anchors, ferries] at hT hA hF
      omega
    simp [feature, targetThreeAnchors, hF, ha3]
    exact p.beta_lt_one
  · have hFpos : 0 < R.ferries := Nat.pos_of_ne_zero hF
    unfold feature
    have hcast : (0 : ℝ) < R.ferries := by exact_mod_cast hFpos
    have hsecond :
        0 ≤ (1 - p.beta) * (R.targetThreeAnchors : ℝ) :=
      mul_nonneg p.one_sub_beta_pos.le (by positivity)
    positivity

/-- Q1-21a, open target three: `r > 3+β`. -/
theorem openScore_gt_three_add_beta
    (p : Parameters) (hT : R.target = 3) :
    3 + p.beta < R.openScore p := by
  by_cases hA0 : R.anchors = 0
  · rw [R.openScore_anchor_free p hA0, hT]
    norm_num
    linarith [p.beta_pos]
  · have hAoneOrTwo : R.anchors = 1 ∨ 2 ≤ R.anchors := by omega
    rcases hAoneOrTwo with hAone | hAtwo
    · have hcredit := R.alpha_credit_le_baseScore_sub_target p hA0
      have hfeature := R.feature_pos_of_target_three_anchor p hT hAone
      unfold openScore
      rw [hT] at hcredit
      norm_num at hcredit
      have hprod : 0 < p.beta * R.feature p :=
        mul_pos p.beta_pos hfeature
      linarith [p.beta_le_alpha]
    · unfold openScore baseScore
      have hAnchors : (2 : ℝ) ≤ R.anchors := by exact_mod_cast hAtwo
      have hB : 0 ≤ p.beta * (R.targetTwoFerries : ℝ) :=
        mul_nonneg p.beta_nonneg (by positivity)
      have hF : 0 ≤ p.beta * R.feature p :=
        mul_nonneg p.beta_nonneg (R.feature_nonneg p)
      rw [hT]
      norm_num
      nlinarith [p.alpha_pos, p.beta_le_alpha]

end RunCounts

end Msverify.K3.Q1

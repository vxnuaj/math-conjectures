/-
Q1-16 and Q1-21a. Exact attainable minima on integer run counts.
For the last row the open minimum at three and the ordinary
minimum at four have the same increment.
-/
import Msverify.K3.Q1.RunAlgebra

namespace Msverify.K3.Q1

noncomputable def Parameters.nu (p : Parameters) : ℝ :=
  min (p.alpha + p.beta * (1 - p.beta)) (3 * p.beta)

theorem Parameters.beta_lt_nu (p : Parameters) : p.beta < p.nu := by
  have h := mul_pos p.beta_pos p.one_sub_beta_pos
  exact lt_min (by linarith [p.beta_le_alpha]) (by linarith [p.beta_pos])

namespace RunCounts
variable (R : RunCounts) (p : Parameters)

private theorem one_anchor_credit (ha : R.anchors = 1) :
    (R.target : ℝ) - 3 + (1 - p.beta) ≤ R.targetTwoFerries + R.feature p := by
  have ht' : R.target + 1 ≤ 3 + R.targetTwoFerries + R.ferries + R.targetThreeAnchors := by
    simp only [target, anchors, targetTwoFerries, ferries, targetThreeAnchors] at ha ⊢
    omega
  have hcast : (R.target : ℝ) + 1 ≤ 3 + R.targetTwoFerries + R.ferries + R.targetThreeAnchors :=
    by exact_mod_cast ht'
  have hn : (R.targetThreeAnchors : ℝ) ≤ 1 := by
    exact_mod_cast (show R.targetThreeAnchors ≤ 1 by
      simp only [anchors, targetThreeAnchors] at ha ⊢
      omega)
  unfold feature
  nlinarith [p.beta_pos]

private theorem many_anchors (ha : 2 ≤ R.anchors) :
    (R.target : ℝ) + p.nu ≤ R.baseScore p := by
  have hu : p.nu ≤ p.alpha + p.beta * (1 - p.beta) := min_le_left _ _
  have hn : (2 : ℝ) ≤ R.anchors := by exact_mod_cast ha
  have h := mul_nonneg p.beta_nonneg (Nat.cast_nonneg (α := ℝ) R.targetTwoFerries)
  unfold baseScore
  nlinarith [p.beta_le_alpha,p.alpha_pos,sq_nonneg p.beta]

theorem openScore_ge_three_nu (ht : R.target = 3) :
    3 + p.nu ≤ R.openScore p := by
  by_cases ha : R.anchors = 0
  · rw [R.openScore_anchor_free p ha,ht]
    norm_num
    linarith [show p.nu ≤ 3 * p.beta from min_le_right _ _]
  by_cases hb : R.anchors = 1
  · have hc := R.one_anchor_credit p hb
    have hu : p.nu ≤ p.alpha + p.beta * (1 - p.beta) := min_le_left _ _
    unfold openScore baseScore
    norm_num [ht,hb] at hc ⊢
    nlinarith [p.beta_pos]
  · have hc := R.many_anchors p (by omega)
    have hn := mul_nonneg p.beta_nonneg (R.feature_nonneg p)
    norm_num [ht] at hc
    unfold openScore
    linarith

theorem ordinaryScore_ge_four_nu (ht : R.target = 4) :
    4 + p.nu ≤ R.ordinaryScore p := by
  by_cases ha : R.anchors = 0
  · rw [R.ordinaryScore_anchor_free p ha (by omega),ht]
    norm_num
    linarith [show p.nu ≤ 3 * p.beta from min_le_right _ _]
  by_cases hb : R.anchors = 1
  · have hc := R.one_anchor_credit p hb
    have hu : p.nu ≤ p.alpha + p.beta * (1 - p.beta) := min_le_left _ _
    have hm := le_max_left (R.feature p - 1) 0
    unfold ordinaryScore baseScore
    norm_num [ht,hb] at hc ⊢
    nlinarith [p.beta_pos]
  · have hc := (R.many_anchors p (by omega)).trans (R.baseScore_le_ordinaryScore p)
    norm_num [ht] at hc
    exact hc

def Scores (score : RunCounts → Parameters → ℝ) (p : Parameters) (t : ℕ) : Set ℝ :=
  {x | ∃ u : RunCounts, u.target = t ∧ score u p = x}

theorem exact_ordinary :
    IsLeast (Scores ordinaryScore p 1) 1 ∧
    IsLeast (Scores ordinaryScore p 2) (2 + p.beta) ∧
    IsLeast (Scores ordinaryScore p 3) (3 + p.mu) ∧
    IsLeast (Scores ordinaryScore p 4) (4 + p.nu) := by
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · exact ⟨⟨0,0,0,1,0⟩,rfl,by norm_num [ordinaryScore,baseScore,feature,anchors,
      target,targetTwoFerries,ferries,targetThreeAnchors]⟩
  · rintro _ ⟨u,hu,rfl⟩
    exact u.ordinaryScore_ge_one p hu
  · exact ⟨⟨0,0,0,0,1⟩,rfl,by norm_num [ordinaryScore,baseScore,feature,anchors,
      target,targetTwoFerries,ferries,targetThreeAnchors]⟩
  · rintro _ ⟨u,hu,rfl⟩
    exact u.ordinaryScore_ge_two_add_beta p hu
  · unfold Parameters.mu
    rcases le_total p.alpha (2 * p.beta) with h | h
    · rw [min_eq_left h]
      refine ⟨⟨0,0,1,0,0⟩,rfl,?_⟩
      norm_num [ordinaryScore,baseScore,feature,anchors,target,targetTwoFerries,
        ferries,targetThreeAnchors]
      exact .inr p.beta_nonneg
    · rw [min_eq_right h]
      refine ⟨⟨0,0,0,3,0⟩,rfl,?_⟩
      norm_num [ordinaryScore,baseScore,feature,anchors,target,targetTwoFerries,
        ferries,targetThreeAnchors]
      ring
  · rintro _ ⟨u,hu,rfl⟩
    exact u.ordinaryScore_ge_three_add_mu p hu
  · unfold Parameters.nu
    rcases le_total (p.alpha + p.beta * (1 - p.beta)) (3 * p.beta) with h | h
    · rw [min_eq_left h]
      refine ⟨⟨0,0,1,1,0⟩,rfl,?_⟩
      norm_num [ordinaryScore,baseScore,feature,anchors,target,targetTwoFerries,
        ferries,targetThreeAnchors]
      rw [max_eq_left (by linarith [p.beta_lt_one])]
      ring
    · rw [min_eq_right h]
      refine ⟨⟨0,0,0,4,0⟩,rfl,?_⟩
      norm_num [ordinaryScore,baseScore,feature,anchors,target,targetTwoFerries,
        ferries,targetThreeAnchors]
      ring
  · rintro _ ⟨u,hu,rfl⟩
    exact u.ordinaryScore_ge_four_nu p hu

theorem exact_open :
    IsLeast (Scores openScore p 1) (1 + p.beta) ∧
    IsLeast (Scores openScore p 2) (2 + p.mu) ∧
    IsLeast (Scores openScore p 3) (3 + p.nu) := by
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · exact ⟨⟨0,0,0,1,0⟩,rfl,by norm_num [openScore,baseScore,feature,anchors,
      target,targetTwoFerries,ferries,targetThreeAnchors]⟩
  · rintro _ ⟨u,hu,rfl⟩
    exact u.openScore_ge_one_add_beta p hu
  · unfold Parameters.mu
    rcases le_total p.alpha (2 * p.beta) with h | h
    · rw [min_eq_left h]
      exact ⟨⟨0,1,0,0,0⟩,rfl,by norm_num [openScore,baseScore,feature,anchors,
        target,targetTwoFerries,ferries,targetThreeAnchors]⟩
    · rw [min_eq_right h]
      refine ⟨⟨0,0,0,2,0⟩,rfl,?_⟩
      norm_num [openScore,baseScore,feature,anchors,target,targetTwoFerries,
        ferries,targetThreeAnchors]
      ring
  · rintro _ ⟨u,hu,rfl⟩
    exact u.openScore_ge_two_add_mu p hu
  · unfold Parameters.nu
    rcases le_total (p.alpha + p.beta * (1 - p.beta)) (3 * p.beta) with h | h
    · rw [min_eq_left h]
      refine ⟨⟨0,0,1,0,0⟩,rfl,?_⟩
      norm_num [openScore,baseScore,feature,anchors,target,targetTwoFerries,
        ferries,targetThreeAnchors]
      ring
    · rw [min_eq_right h]
      refine ⟨⟨0,0,0,3,0⟩,rfl,?_⟩
      norm_num [openScore,baseScore,feature,anchors,target,targetTwoFerries,
        ferries,targetThreeAnchors]
      ring
  · rintro _ ⟨u,hu,rfl⟩
    exact u.openScore_ge_three_nu p hu

end RunCounts
end Msverify.K3.Q1

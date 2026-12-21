/-
Arithmetic and scope controls for the historical transition tables.
-/
import Msverify.K3.Q1.ResidualPC1

namespace Msverify.K3.Q1.Residual
noncomputable section

variable (p : Parameters)

/-- The five strict difference bounds in PC1D §4, in printed order. -/
theorem strict_differences :
    0 < 1 - p.alpha ∧
    0 < 1 - p.alpha + p.beta ∧
    0 < 1 + p.mu - p.alpha ∧
    0 < 1 + p.mu - p.alpha - p.beta ∧
    0 < 2 + p.mu - p.alpha - 2 * p.beta := by
  have ha := p.alpha_lt_one
  have hb := p.beta_lt_one
  have h := p.beta_le_mu
  have hp := p.beta_pos
  constructor <;> try linarith
  constructor <;> try linarith
  constructor <;> try linarith
  constructor <;> linarith

/-- These simplifications apply to differences four and five. -/
theorem indexed_differences :
    (p.mu = p.alpha →
      1 + p.mu - p.alpha - p.beta = 1 - p.beta ∧
      2 + p.mu - p.alpha - 2 * p.beta = 2 - 2 * p.beta) ∧
    (p.mu = 2 * p.beta →
      1 + p.mu - p.alpha - p.beta = 1 + p.beta - p.alpha ∧
      2 + p.mu - p.alpha - 2 * p.beta = 2 - p.alpha) := by
  constructor <;> intro h <;> rw [h] <;> constructor <;> ring

def a1 : RunCounts := ⟨1,0,0,0,0⟩
def b1 : RunCounts := ⟨0,0,0,1,0⟩

/-- Ordinary continuation with A1 over one thin exit adds α,
strictly more than α−β. The open continuation adds α−β. -/
theorem a1_delta (s : PC1State) (h : 3 ≤ s.ordinary) :
    (pc1Step p s ⟨1,0,false⟩ a1).ordinary = s.ordinary + p.alpha ∧
    s.ordinary + p.alpha - p.beta < (pc1Step p s ⟨1,0,false⟩ a1).ordinary ∧
    s.openThread - (PC1Gap.mk 1 0 false).openCost p + a1.openScore p =
      s.openThread + p.alpha - p.beta := by
  have hq : a1.ordinaryScore p = 1 + p.alpha := by
    norm_num [a1,RunCounts.ordinaryScore,RunCounts.baseScore,RunCounts.feature,
      RunCounts.target,RunCounts.anchors,RunCounts.ferries,RunCounts.targetThreeAnchors,
      RunCounts.targetTwoFerries,max_def]
  have hr : a1.openScore p = 1 + p.alpha := by
    norm_num [a1,RunCounts.openScore,RunCounts.baseScore,RunCounts.feature,
      RunCounts.target,RunCounts.anchors,RunCounts.ferries,RunCounts.targetThreeAnchors,
      RunCounts.targetTwoFerries]
  have he : (pc1Step p s ⟨1,0,false⟩ a1).ordinary = s.ordinary + p.alpha := by
    norm_num [pc1Step,PC1Gap.ordinaryCost,hq]
    rw [max_eq_right (by linarith)]
    ring
  refine ⟨he,by rw [he]; linarith [p.beta_pos],?_⟩
  norm_num [PC1Gap.openCost,PC1Gap.ordinaryCost,hr]
  ring

private theorem b1score : b1.ordinaryScore p = 1 := by
  norm_num [b1,RunCounts.ordinaryScore,RunCounts.baseScore,RunCounts.feature,
    RunCounts.target,RunCounts.anchors,RunCounts.ferries,RunCounts.targetThreeAnchors,
    RunCounts.targetTwoFerries]

/-- Dropping separation makes the numerical S2X transition false. -/
theorem no_separation :
    let s : S2XState := ⟨2,2⟩
    let t := s2xStep p s ⟨0,0⟩ b1
    s.balance ≤ s2xPotential p s.level ∧ s.level ≤ p.C ∧
      t.level ≤ p.C ∧ s2xPotential p t.level < t.balance := by
  have ht : b1.target = 1 := rfl
  have h3 : (3 : ℝ) < 3 + p.beta := by linarith [p.beta_pos]
  have h2 : (2 : ℝ) < 3 + p.beta := by linarith [p.beta_pos]
  norm_num [s2xStep,S2XGap.raw,S2XGap.adjusted,b1score,ht,s2xPotential,h2,h3,Parameters.C]
  constructor <;> linarith [p.alpha_pos,p.beta_pos]

/-- With an already-seen star, another star can defeat the numerical
row-2 invariant. No claim of graph reachability of this state. -/
theorem repeated_star :
    let s : PC1State := ⟨2, 2 + p.mu, 2, true⟩
    let t := pc1Step p s ⟨0,0,true⟩ b1
    PC1Invariant p s.starSeen s.balance s.ordinary s.openThread ∧
      t.ordinary ≤ p.C ∧ ¬ PC1Invariant p t.starSeen t.balance t.ordinary t.openThread := by
  intro s t
  have ht : b1.target = 1 := rfl
  have hl : t.ordinary = 2 - p.beta := by
    simp [t,s,pc1Step,PC1Gap.ordinaryCost,b1score]
    rw [max_eq_right (by linarith [p.beta_lt_one])]
    ring
  refine ⟨pc1Invariant_of_two p true le_rfl le_rfl le_rfl, ?_, ?_⟩
  · rw [hl]
    unfold Parameters.C
    linarith [p.beta_pos,p.alpha_pos]
  · intro he
    have hbal : 2 ≤ t.balance := by norm_num [s,t,pc1Step,PC1Gap.raw,ht]
    have hb : (2 : ℝ) ≤ t.ordinary := (he.row_two hbal).1
    linarith [p.beta_pos]

end
end Msverify.K3.Q1.Residual

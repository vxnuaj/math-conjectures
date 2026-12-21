/-
Independent transition arguments for Q1-17 and Q1-22.
D is the integer level surviving the preceding gap. The open proof
uses a single pair of bounds for all costs and both star histories.
-/
import Msverify.K3.Q1.Minima
import Msverify.K3.Q1.PC1OrderedModel

namespace Msverify.K3.Q1.Residual

variable (p : Parameters)

theorem run_limit (x : RunCounts) (hx : x.ordinaryScore p ≤ p.C) :
    x.target ≤ 3 := by
  by_cases h4 : x.target = 4
  · have h := x.ordinaryScore_ge_four_nu p h4
    unfold Parameters.C at hx
    linarith [p.beta_lt_nu,p.alpha_lt_one]
  have h := (x.target_le_ordinaryScore p).trans hx
  have ht : x.target < 5 := by exact_mod_cast h.trans_lt p.C_lt_five
  omega

theorem boost (x : RunCounts) (hx : x.ordinaryScore p ≤ p.C)
    (h : 2 ≤ x.target) : (x.target : ℝ) + p.beta ≤ x.ordinaryScore p := by
  have hm := run_limit p x hx
  have ht : x.target = 2 ∨ x.target = 3 := by omega
  rcases ht with ht | ht
  · simpa [ht] using x.ordinaryScore_ge_two_add_beta p ht
  · norm_num [ht]
    linarith [x.ordinaryScore_ge_three_add_mu p ht,p.beta_le_mu]

/-- A surviving positive four-level potential pays one extra β at
level two of the residual. This bound also handles trailing gaps. -/
theorem sx_carry (L : ℝ) (g : S2XGap) (hu : 1 ≤ g.raw)
    (hd : (g.raw : ℤ) < s2xPotential p L) :
    (s2xPotential p L - g.raw = 1 ∧ 1 ≤ L - g.adjusted p) ∨
    (s2xPotential p L - g.raw = 2 ∧ 2 + p.beta ≤ L - g.adjusted p) := by
  have ht := s2xPotential.le_three p L
  by_cases h3 : s2xPotential p L = 3
  · have hL := s2xPotential.three_add_beta_le_of_eq_three p h3
    have hc : g.raw = 1 ∨ g.raw = 2 := by omega
    rcases hc with hc | hc
    · exact .inr ⟨by omega,by rw [g.adjusted_eq_one p hc]; linarith⟩
    · left
      refine ⟨by omega, ?_⟩
      rcases g.adjusted_of_raw_eq_two p hc with he | he <;>
        linarith [p.beta_pos]
  · have hL := s2xPotential.two_le_of_eq_two p (L := L) (by omega)
    exact .inl ⟨by omega,by rw [g.adjusted_eq_one p (by omega)]; linarith⟩

theorem sx_next (s : S2XState) (g : S2XGap) (x : RunCounts)
    (hi : s.balance ≤ s2xPotential p s.level)
    (hx : 0 < x.target)
    (ha : 1 ≤ g.raw ∨ s.level = p.C ∨ s2xPotential p s.level ≤ g.raw)
    (hn : (s2xStep p s g x).level ≤ p.C) :
    (s2xStep p s g x).balance ≤ s2xPotential p (s2xStep p s g x).level := by
  let L := (s2xStep p s g x).level
  have hr : x.ordinaryScore p ≤ L := le_max_left _ _
  have he : s.level - g.adjusted p + x.ordinaryScore p ≤ L := le_max_right _ _
  have hc := hr.trans hn
  change s.balance - g.raw + x.target ≤ s2xPotential p L
  by_cases hz : s2xPotential p s.level ≤ g.raw
  · have hb := (target_le_potential_ordinary p x hx hc).trans (s2xPotential.mono p hr)
    omega
  have hu : 1 ≤ g.raw := by
    rcases ha with ha | ha | ha
    · exact ha
    · by_contra hh
      have hg : g.adjusted p = 0 := by
        unfold S2XGap.raw at hh
        have ht : g.thin = 0 := by omega
        have hm : g.mid = 0 := by omega
        simp [S2XGap.adjusted,ht,hm]
      have htp : (0 : ℝ) < x.target := by exact_mod_cast hx
      rw [ha,hg] at he
      exact (show L ≤ p.C from hn).not_gt (by linarith [x.target_le_ordinaryScore p])
    · exact (hz ha).elim
  obtain h | h := sx_carry p s.level g hu (lt_of_not_ge hz)
  · by_cases ht : x.target = 1
    · have hL : 2 ≤ L := by linarith [h.2,x.ordinaryScore_ge_one p ht]
      have := s2xPotential.two_le_of_two_le p hL
      omega
    · have hb := boost p x hc (by omega)
      have hcast : (2 : ℝ) ≤ x.target := by exact_mod_cast (show 2 ≤ x.target by omega)
      have hL := s2xPotential.eq_three_of_three_add_beta_le p
        (L := L) (by linarith [h.2])
      have ht3 : x.target < 3 := by
        have hc' : L ≤ 3 + p.alpha + p.beta := hn
        exact_mod_cast (show (x.target : ℝ) < 3 by linarith [h.2,p.alpha_lt_one])
      omega
  · have ht : x.target = 1 := by
      have hc' : L ≤ 3 + p.alpha + p.beta := hn
      have hlt : x.target < 2 := by
        exact_mod_cast (show (x.target : ℝ) < 2 by
          linarith [h.2,x.target_le_ordinaryScore p,p.alpha_lt_one])
      omega
    have hL := s2xPotential.eq_three_of_three_add_beta_le p
      (L := L) (by linarith [h.2,x.ordinaryScore_ge_one p ht])
    omega

theorem sx_trace {src : Bool} {s : S2XState} (h : S2XNoncertifyingTrace p src s) :
    s.balance ≤ s2xPotential p s.level := by
  induction h with
  | initial => exact s2xInitialState_invariant p src
  | step _ g x hx ha hn ih => exact sx_next p _ g x ih hx ha hn

theorem sx_tail (L : ℝ) (g : S2XGap) :
    s2xPotential p L - g.raw ≤ s2xPotential p (L - g.adjusted p) := by
  by_cases hz : g.raw = 0
  · unfold S2XGap.raw at hz
    have ht : g.thin = 0 := by omega
    have hm : g.mid = 0 := by omega
    simp [S2XGap.raw,S2XGap.adjusted,ht,hm]
  by_cases hh : (g.raw : ℤ) < s2xPotential p L
  · rcases sx_carry p L g (by omega) hh with ⟨he,h⟩ | ⟨he,h⟩
    · rw [he]; exact s2xPotential.one_le_of_one_le p h
    · rw [he]; exact s2xPotential.two_le_of_two_le p (by linarith [p.beta_pos])
  · have := s2xPotential.nonneg p (L - g.adjusted p)
    omega

theorem sx_impossible (m : S2XScoreModel p) : False := by
  obtain ⟨s,hs⟩ := exists_s2xExecution p m.sourceInside m.steps
  have hi := sx_trace p (m.execution_trace hs ⟨[],by simp⟩)
  have h := (sx_tail p s.level m.trailing).trans
    (s2xPotential.mono p (m.terminal_bound hs))
  rw [potential_terminalWeight] at h
  have hb := hs.balance
  have hv := m.violation
  omega

end Msverify.K3.Q1.Residual

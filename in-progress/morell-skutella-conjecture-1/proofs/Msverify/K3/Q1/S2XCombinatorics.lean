/-
# S2XCombinatorics.lean — the all-length Q1 potential argument

This file formalizes the discrete part of the placement-complete S2X-q1
proof.  It proves the local run bounds, the four-level potential
transition, the trailing-exit transition, and the terminal-placement
identity for arbitrary real parameters satisfying the exact Q1 regime.

No finite enumeration is used.
-/
import Msverify.K3.Q1.RunAlgebra

namespace Msverify.K3.Q1

open RunCounts

/-- The four-level potential from the S2X proof. -/
noncomputable def s2xPotential (p : Parameters) (L : ℝ) : ℤ :=
  if L < 1 then 0
  else if L < 2 then 1
  else if L < 3 + p.beta then 2
  else 3

namespace s2xPotential

variable (p : Parameters)

theorem nonneg (L : ℝ) : 0 ≤ s2xPotential p L := by
  unfold s2xPotential
  split_ifs <;> omega

theorem le_three (L : ℝ) : s2xPotential p L ≤ 3 := by
  unfold s2xPotential
  split_ifs <;> omega

theorem zero : s2xPotential p 0 = 0 := by
  simp [s2xPotential]

theorem C : s2xPotential p p.C = 3 := by
  have hthree : 3 + p.beta ≤ p.C := by
    unfold Parameters.C
    linarith [p.alpha_pos]
  have hone : ¬p.C < 1 := by
    unfold Parameters.C
    linarith [p.alpha_pos, p.beta_pos]
  have htwo : ¬p.C < 2 := by
    unfold Parameters.C
    linarith [p.alpha_pos, p.beta_pos]
  simp [s2xPotential, hone, htwo, not_lt_of_ge hthree]

theorem one_le_of_one_le {L : ℝ} (hL : 1 ≤ L) :
    1 ≤ s2xPotential p L := by
  unfold s2xPotential
  simp [not_lt_of_ge hL]
  split_ifs <;> omega

theorem two_le_of_two_le {L : ℝ} (hL : 2 ≤ L) :
    2 ≤ s2xPotential p L := by
  unfold s2xPotential
  have h1 : ¬L < 1 := by linarith
  have h2 : ¬L < 2 := not_lt_of_ge hL
  simp [h1, h2]
  split_ifs <;> omega

theorem eq_three_of_three_add_beta_le {L : ℝ}
    (hL : 3 + p.beta ≤ L) :
    s2xPotential p L = 3 := by
  unfold s2xPotential
  have h1 : ¬L < 1 := by linarith [p.beta_pos]
  have h2 : ¬L < 2 := by linarith [p.beta_pos]
  have h3 : ¬L < 3 + p.beta := not_lt_of_ge hL
  simp [h1, h2, h3]

theorem two_le_of_eq_two {L : ℝ}
    (h : s2xPotential p L = 2) : 2 ≤ L := by
  by_contra hnot
  have hlt : L < 2 := lt_of_not_ge hnot
  by_cases hone : L < 1
  · simp [s2xPotential, hone] at h
  · simp [s2xPotential, hone, hlt] at h

theorem three_add_beta_le_of_eq_three {L : ℝ}
    (h : s2xPotential p L = 3) : 3 + p.beta ≤ L := by
  by_contra hnot
  have hlt : L < 3 + p.beta := lt_of_not_ge hnot
  by_cases hone : L < 1
  · simp [s2xPotential, hone] at h
  · by_cases htwo : L < 2
    · simp [s2xPotential, hone, htwo] at h
    · simp [s2xPotential, hone, htwo, hlt] at h

theorem mono {L M : ℝ} (hLM : L ≤ M) :
    s2xPotential p L ≤ s2xPotential p M := by
  by_cases hLone : L < 1
  · simp [s2xPotential, hLone]
    exact nonneg p M
  · by_cases hLtwo : L < 2
    · have hMone : 1 ≤ M := by linarith
      have hright := one_le_of_one_le p hMone
      simp [s2xPotential, hLone, hLtwo]
      exact hright
    · by_cases hLthree : L < 3 + p.beta
      · have hMtwo : 2 ≤ M := by linarith
        have hright := two_le_of_two_le p hMtwo
        simp [s2xPotential, hLone, hLtwo, hLthree]
        exact hright
      · have hMthree : 3 + p.beta ≤ M := by linarith
        rw [eq_three_of_three_add_beta_le p hMthree]
        simp [s2xPotential, hLone, hLtwo, hLthree]

end s2xPotential

/-- A gap between positive entry-runs in the S2X word. -/
structure S2XGap where
  thin : ℕ
  mid : ℕ

namespace S2XGap

variable (g : S2XGap)

def raw : ℕ := g.thin + 2 * g.mid

noncomputable def adjusted (p : Parameters) : ℝ :=
  g.thin + (2 + p.beta) * g.mid

theorem adjusted_nonneg (p : Parameters) : 0 ≤ g.adjusted p := by
  unfold adjusted
  have hcoefficient : 0 ≤ 2 + p.beta := by linarith [p.beta_pos]
  positivity

theorem raw_eq_one (h : g.raw = 1) :
    g.thin = 1 ∧ g.mid = 0 := by
  unfold raw at h
  omega

theorem adjusted_eq_one (p : Parameters) (h : g.raw = 1) :
    g.adjusted p = 1 := by
  obtain ⟨ht, hm⟩ := g.raw_eq_one h
  simp [adjusted, ht, hm]

theorem raw_eq_two (h : g.raw = 2) :
    (g.thin = 2 ∧ g.mid = 0) ∨
      (g.thin = 0 ∧ g.mid = 1) := by
  unfold raw at h
  omega

theorem adjusted_of_raw_eq_two (p : Parameters) (h : g.raw = 2) :
    g.adjusted p = 2 ∨ g.adjusted p = 2 + p.beta := by
  rcases g.raw_eq_two h with ⟨ht, hm⟩ | ⟨ht, hm⟩
  · left
    simp [adjusted, ht, hm]
  · right
    simp [adjusted, ht, hm]

end S2XGap

/-- The target of a positive, noncertifying run is bounded by the
potential of its own ordinary score. -/
theorem target_le_potential_ordinary
    (p : Parameters) (R : RunCounts)
    (hpos : 0 < R.target)
    (hscore : R.ordinaryScore p ≤ p.C) :
    (R.target : ℤ) ≤ s2xPotential p (R.ordinaryScore p) := by
  have hthree := R.target_le_three_of_ordinaryScore_le_C p hscore
  have hcases : R.target = 1 ∨ R.target = 2 ∨ R.target = 3 := by
    omega
  rcases hcases with hT | hT | hT
  · have hq := R.ordinaryScore_ge_one p hT
    have hp := s2xPotential.one_le_of_one_le p hq
    norm_num [hT] at hp ⊢
    exact hp
  · have hq := R.ordinaryScore_ge_two_add_beta p hT
    have htwo : (2 : ℝ) ≤ R.ordinaryScore p := by
      linarith [p.beta_pos]
    have hp := s2xPotential.two_le_of_two_le p htwo
    norm_num [hT] at hp ⊢
    exact hp
  · have hq := R.ordinaryScore_ge_three_add_mu p hT
    have hthreeBeta : 3 + p.beta ≤ R.ordinaryScore p := by
      linarith [p.beta_le_mu]
    have hp := s2xPotential.eq_three_of_three_add_beta_le p hthreeBeta
    norm_num [hT, hp]

/-- Q1-17: the exact four-level S2X transition.  The disjunction
`1 ≤ raw ∨ L = C` is precisely what is needed for, respectively,
gaps between distinct runs and the source-inside initial frame. -/
theorem s2x_potential_transition
    (p : Parameters) (L : ℝ) (V : ℤ)
    (g : S2XGap) (R : RunCounts)
    (hpos : 0 < R.target)
    (hV : V ≤ s2xPotential p L)
    (hgap :
      1 ≤ g.raw ∨ L = p.C ∨
        s2xPotential p L ≤ (g.raw : ℤ))
    (hnext :
      max (R.ordinaryScore p)
        (L - g.adjusted p + R.ordinaryScore p) ≤ p.C) :
    V - (g.raw : ℤ) + R.target ≤
      s2xPotential p
        (max (R.ordinaryScore p)
          (L - g.adjusted p + R.ordinaryScore p)) := by
  let q := R.ordinaryScore p
  let L' := max q (L - g.adjusted p + q)
  have hqL : q ≤ L' := le_max_left _ _
  have hqC : q ≤ p.C := hqL.trans hnext
  have htPhi := target_le_potential_ordinary p R hpos hqC
  have hphiMono :
      s2xPotential p q ≤ s2xPotential p L' :=
    s2xPotential.mono p hqL
  by_cases hreset :
      s2xPotential p L ≤ (g.raw : ℤ)
  · have htarget :
        (R.target : ℤ) ≤ s2xPotential p L' :=
      htPhi.trans hphiMono
    change V - (g.raw : ℤ) + (R.target : ℤ) ≤
      s2xPotential p L'
    omega
  · have hrawPos : 1 ≤ g.raw := by
      rcases hgap with hpositive | hLC | hreset'
      · exact hpositive
      · by_contra hzero
        have hgzero : g.raw = 0 := by omega
        have hadjusted : g.adjusted p = 0 := by
          unfold S2XGap.raw at hgzero
          have ht : g.thin = 0 := by omega
          have hm : g.mid = 0 := by omega
          simp [S2XGap.adjusted, ht, hm]
        have hqpos : 0 < q := by
          have htargetScore := R.target_le_ordinaryScore p
          change (R.target : ℝ) ≤ q at htargetScore
          have hposR : (0 : ℝ) < R.target := by
            exact_mod_cast hpos
          exact hposR.trans_le htargetScore
        have hlarge : p.C < L' := by
          dsimp [L']
          rw [hLC, hadjusted]
          simp only [sub_zero]
          calc
            p.C < p.C + q := by linarith
            _ ≤ max q (p.C + q) := le_max_right _ _
        have hnext' : L' ≤ p.C := hnext
        exact (not_lt_of_ge hnext') hlarge
      · exact (hreset hreset').elim
    have hvBound := s2xPotential.le_three p L
    have hcases :
        (s2xPotential p L = 2 ∧ g.raw = 1) ∨
        (s2xPotential p L = 3 ∧ g.raw = 1) ∨
        (s2xPotential p L = 3 ∧ g.raw = 2) := by
      have hrawCast : (1 : ℤ) ≤ g.raw := by exact_mod_cast hrawPos
      omega
    have htThree := R.target_le_three_of_ordinaryScore_le_C p hqC
    have htCases : R.target = 1 ∨ R.target = 2 ∨ R.target = 3 := by
      omega
    rcases hcases with hcase | hcase | hcase
    · obtain ⟨hphi, hraw⟩ := hcase
      have hL : 2 ≤ L := s2xPotential.two_le_of_eq_two p hphi
      have hE : g.adjusted p = 1 := g.adjusted_eq_one p hraw
      rcases htCases with hT | hT | hT
      · have hq := R.ordinaryScore_ge_one p hT
        change 1 ≤ q at hq
        have hLtwo : 2 ≤ L' := by
          dsimp [L']
          have := le_max_right q (L - g.adjusted p + q)
          rw [hE] at this ⊢
          linarith
        have hpot := s2xPotential.two_le_of_two_le p hLtwo
        change V - (g.raw : ℤ) + (R.target : ℤ) ≤
          s2xPotential p L'
        norm_num [hraw, hT] at hV ⊢
        omega
      · have hq := R.ordinaryScore_ge_two_add_beta p hT
        change 2 + p.beta ≤ q at hq
        have hLthree : 3 + p.beta ≤ L' := by
          dsimp [L']
          have := le_max_right q (L - g.adjusted p + q)
          rw [hE] at this ⊢
          linarith
        have hpot :=
          s2xPotential.eq_three_of_three_add_beta_le p hLthree
        change V - (g.raw : ℤ) + (R.target : ℤ) ≤
          s2xPotential p L'
        norm_num [hraw, hT, hpot] at hV ⊢
        omega
      · have hq := R.ordinaryScore_ge_three_add_mu p hT
        change 3 + p.mu ≤ q at hq
        have hlarge : p.C < L' := by
          dsimp [L']
          have := le_max_right q (L - g.adjusted p + q)
          rw [hE] at this ⊢
          unfold Parameters.C
          linarith [p.beta_le_mu, p.alpha_lt_one]
        exact (not_lt_of_ge hnext hlarge).elim
    · obtain ⟨hphi, hraw⟩ := hcase
      have hL : 3 + p.beta ≤ L :=
        s2xPotential.three_add_beta_le_of_eq_three p hphi
      have hE : g.adjusted p = 1 := g.adjusted_eq_one p hraw
      rcases htCases with hT | hT | hT
      · have hq := R.ordinaryScore_ge_one p hT
        change 1 ≤ q at hq
        have hLthree : 3 + p.beta ≤ L' := by
          dsimp [L']
          have := le_max_right q (L - g.adjusted p + q)
          rw [hE] at this ⊢
          linarith
        have hpot :=
          s2xPotential.eq_three_of_three_add_beta_le p hLthree
        change V - (g.raw : ℤ) + (R.target : ℤ) ≤
          s2xPotential p L'
        norm_num [hraw, hT, hpot] at hV ⊢
        omega
      · have hq := R.ordinaryScore_ge_two_add_beta p hT
        change 2 + p.beta ≤ q at hq
        have hlarge : p.C < L' := by
          dsimp [L']
          have := le_max_right q (L - g.adjusted p + q)
          rw [hE] at this ⊢
          unfold Parameters.C
          linarith [p.alpha_lt_one, p.beta_pos]
        exact (not_lt_of_ge hnext hlarge).elim
      · have hq := R.ordinaryScore_ge_three_add_mu p hT
        change 3 + p.mu ≤ q at hq
        have hlarge : p.C < L' := by
          dsimp [L']
          have := le_max_right q (L - g.adjusted p + q)
          rw [hE] at this ⊢
          unfold Parameters.C
          linarith [p.alpha_lt_one, p.mu_pos]
        exact (not_lt_of_ge hnext hlarge).elim
    · obtain ⟨hphi, hraw⟩ := hcase
      have hL : 3 + p.beta ≤ L :=
        s2xPotential.three_add_beta_le_of_eq_three p hphi
      rcases g.adjusted_of_raw_eq_two p hraw with hE | hE
      · rcases htCases with hT | hT | hT
        · have hq := R.ordinaryScore_ge_one p hT
          change 1 ≤ q at hq
          have hLtwo : 2 ≤ L' := by
            dsimp [L']
            have := le_max_right q (L - g.adjusted p + q)
            rw [hE] at this ⊢
            linarith [p.beta_pos]
          have hpot := s2xPotential.two_le_of_two_le p hLtwo
          change V - (g.raw : ℤ) + (R.target : ℤ) ≤
            s2xPotential p L'
          norm_num [hraw, hT] at hV ⊢
          omega
        · have hq := R.ordinaryScore_ge_two_add_beta p hT
          change 2 + p.beta ≤ q at hq
          have hLthree : 3 + p.beta ≤ L' := by
            dsimp [L']
            have := le_max_right q (L - g.adjusted p + q)
            rw [hE] at this ⊢
            linarith [p.beta_pos]
          have hpot :=
            s2xPotential.eq_three_of_three_add_beta_le p hLthree
          change V - (g.raw : ℤ) + (R.target : ℤ) ≤
            s2xPotential p L'
          norm_num [hraw, hT, hpot] at hV ⊢
          omega
        · have hq := R.ordinaryScore_ge_three_add_mu p hT
          change 3 + p.mu ≤ q at hq
          have hlarge : p.C < L' := by
            dsimp [L']
            have := le_max_right q (L - g.adjusted p + q)
            rw [hE] at this ⊢
            unfold Parameters.C
            linarith [p.mu_pos, p.alpha_lt_one]
          exact (not_lt_of_ge hnext hlarge).elim
      · rcases htCases with hT | hT | hT
        · have hq := R.ordinaryScore_ge_one p hT
          change 1 ≤ q at hq
          have hLtwo : 2 ≤ L' := by
            dsimp [L']
            have := le_max_right q (L - g.adjusted p + q)
            rw [hE] at this ⊢
            linarith
          have hpot := s2xPotential.two_le_of_two_le p hLtwo
          change V - (g.raw : ℤ) + (R.target : ℤ) ≤
            s2xPotential p L'
          norm_num [hraw, hT] at hV ⊢
          omega
        · have hq := R.ordinaryScore_ge_two_add_beta p hT
          change 2 + p.beta ≤ q at hq
          have hLthree : 3 + p.beta ≤ L' := by
            dsimp [L']
            have := le_max_right q (L - g.adjusted p + q)
            rw [hE] at this ⊢
            linarith
          have hpot :=
            s2xPotential.eq_three_of_three_add_beta_le p hLthree
          change V - (g.raw : ℤ) + (R.target : ℤ) ≤
            s2xPotential p L'
          norm_num [hraw, hT, hpot] at hV ⊢
          omega
        · have hq := R.ordinaryScore_ge_three_add_mu p hT
          change 3 + p.mu ≤ q at hq
          have hlarge : p.C < L' := by
            dsimp [L']
            have := le_max_right q (L - g.adjusted p + q)
            rw [hE] at this ⊢
            unfold Parameters.C
            linarith [p.beta_le_mu, p.alpha_lt_one]
          exact (not_lt_of_ge hnext hlarge).elim

/-- The same three cases control an arbitrary trailing exit block. -/
theorem s2x_terminal_exit_transition
    (p : Parameters) (L : ℝ) (V : ℤ) (g : S2XGap)
    (hV : V ≤ s2xPotential p L) :
    V - (g.raw : ℤ) ≤ s2xPotential p (L - g.adjusted p) := by
  by_cases hzero : g.raw = 0
  · have ht : g.thin = 0 := by
      unfold S2XGap.raw at hzero
      omega
    have hm : g.mid = 0 := by
      unfold S2XGap.raw at hzero
      omega
    have hE : g.adjusted p = 0 := by
      simp [S2XGap.adjusted, ht, hm]
    simp [hzero, hE]
    exact hV
  by_cases hreset :
      s2xPotential p L ≤ (g.raw : ℤ)
  · have hnonneg := s2xPotential.nonneg p (L - g.adjusted p)
    omega
  · have hrawPos : 1 ≤ g.raw := by
      omega
    have hvBound := s2xPotential.le_three p L
    have hcases :
        (s2xPotential p L = 2 ∧ g.raw = 1) ∨
        (s2xPotential p L = 3 ∧ g.raw = 1) ∨
        (s2xPotential p L = 3 ∧ g.raw = 2) := by
      have hrawCast : (1 : ℤ) ≤ g.raw := by exact_mod_cast hrawPos
      omega
    rcases hcases with hcase | hcase | hcase
    · obtain ⟨hphi, hraw⟩ := hcase
      have hL : 2 ≤ L := s2xPotential.two_le_of_eq_two p hphi
      have hE : g.adjusted p = 1 := g.adjusted_eq_one p hraw
      have hpot :
          1 ≤ s2xPotential p (L - g.adjusted p) := by
        apply s2xPotential.one_le_of_one_le
        rw [hE]
        linarith
      omega
    · obtain ⟨hphi, hraw⟩ := hcase
      have hL : 3 + p.beta ≤ L :=
        s2xPotential.three_add_beta_le_of_eq_three p hphi
      have hE : g.adjusted p = 1 := g.adjusted_eq_one p hraw
      have hpot :
          2 ≤ s2xPotential p (L - g.adjusted p) := by
        apply s2xPotential.two_le_of_two_le
        rw [hE]
        linarith [p.beta_pos]
      omega
    · obtain ⟨hphi, hraw⟩ := hcase
      have hL : 3 + p.beta ≤ L :=
        s2xPotential.three_add_beta_le_of_eq_three p hphi
      rcases g.adjusted_of_raw_eq_two p hraw with hE | hE
      · have hpot :
            1 ≤ s2xPotential p (L - g.adjusted p) := by
          apply s2xPotential.one_le_of_one_le
          rw [hE]
          linarith [p.beta_pos]
        omega
      · have hpot :
            1 ≤ s2xPotential p (L - g.adjusted p) := by
          apply s2xPotential.one_le_of_one_le
          rw [hE]
          linarith
        omega

/-- Placement boundary weight
`h = i₁(1+α)+i₂(1+β)+i₃`. -/
noncomputable def terminalWeight
    (p : Parameters) (i1 i2 i3 : Bool) : ℝ :=
  (if i1 then 1 + p.alpha else 0) +
  (if i2 then 1 + p.beta else 0) +
  (if i3 then 1 else 0)

def terminalCount (i1 i2 i3 : Bool) : ℤ :=
  (if i1 then 1 else 0) +
  (if i2 then 1 else 0) +
  (if i3 then 1 else 0)

/-- Q1-18: all eight terminal placements satisfy `Φ(h)=I`. -/
theorem potential_terminalWeight
    (p : Parameters) (i1 i2 i3 : Bool) :
    s2xPotential p (terminalWeight p i1 i2 i3) =
      terminalCount i1 i2 i3 := by
  cases i1 <;> cases i2 <;> cases i3 <;>
    simp only [terminalWeight, terminalCount, Bool.false_eq_true,
      ↓reduceIte] <;>
    unfold s2xPotential <;>
    split_ifs <;> norm_num at * <;>
    linarith [p.alpha_pos, p.beta_pos, p.alpha_lt_one,
      p.beta_lt_one, p.beta_le_alpha]

/-! ## Arbitrary-length trace and terminal contradiction -/

structure S2XState where
  level : ℝ
  balance : ℤ

noncomputable def s2xInitialState
    (p : Parameters) (sourceInside : Bool) : S2XState :=
  if sourceInside then ⟨p.C, 3⟩ else ⟨0, 0⟩

noncomputable def s2xStep
    (p : Parameters) (state : S2XState)
    (gap : S2XGap) (run : RunCounts) : S2XState :=
  ⟨max (run.ordinaryScore p)
      (state.level - gap.adjusted p + run.ordinaryScore p),
    state.balance - (gap.raw : ℤ) + run.target⟩

theorem s2xInitialState_invariant
    (p : Parameters) (sourceInside : Bool) :
    (s2xInitialState p sourceInside).balance ≤
      s2xPotential p (s2xInitialState p sourceInside).level := by
  cases sourceInside
  · simp [s2xInitialState, s2xPotential.zero]
  · simp [s2xInitialState, s2xPotential.C]

/-- A trace of arbitrarily many positive runs in which no prefix or
internal enhanced frame has yet certified infeasibility. -/
inductive S2XNoncertifyingTrace
    (p : Parameters) (sourceInside : Bool) : S2XState → Prop
  | initial :
      S2XNoncertifyingTrace p sourceInside
        (s2xInitialState p sourceInside)
  | step {state : S2XState}
      (prior : S2XNoncertifyingTrace p sourceInside state)
      (gap : S2XGap) (run : RunCounts)
      (run_positive : 0 < run.target)
      (gap_admissible :
        1 ≤ gap.raw ∨ state.level = p.C ∨
          s2xPotential p state.level ≤ (gap.raw : ℤ))
      (no_certificate : (s2xStep p state gap run).level ≤ p.C) :
      S2XNoncertifyingTrace p sourceInside
        (s2xStep p state gap run)

/-- Q1-17, all-length form: the potential invariant holds after every
finite noncertifying run trace. -/
theorem S2XNoncertifyingTrace.invariant
    {p : Parameters} {sourceInside : Bool} {state : S2XState}
    (trace : S2XNoncertifyingTrace p sourceInside state) :
    state.balance ≤ s2xPotential p state.level := by
  induction trace with
  | initial =>
      exact s2xInitialState_invariant p sourceInside
  | @step state prior gap run hpositive hadmissible hnocert ih =>
      exact s2x_potential_transition p state.level state.balance
        gap run hpositive ih hadmissible hnocert

/-- The first gap of a compressed word always satisfies the transition
side condition: source-outside starts at potential zero, while
source-inside starts at level `C`. -/
theorem s2xInitialGap_admissible
    (p : Parameters) (sourceInside : Bool) (gap : S2XGap) :
    1 ≤ gap.raw ∨
      (s2xInitialState p sourceInside).level = p.C ∨
      s2xPotential p (s2xInitialState p sourceInside).level ≤
        (gap.raw : ℤ) := by
  cases sourceInside
  · right
    right
    simp [s2xInitialState, s2xPotential.zero]
  · right
    left
    simp [s2xInitialState]

/-- Q1-14/Q1-18: after any finite noncertifying trace, the
placement-specific suffix/global bound contradicts the exact violation
count.  This covers a trace with no positive run as well. -/
theorem s2x_terminal_placement_contradiction
    (p : Parameters) (sourceInside i1 i2 i3 : Bool)
    (state : S2XState)
    (trace : S2XNoncertifyingTrace p sourceInside state)
    (trailing : S2XGap)
    (no_terminal_certificate :
      state.level - trailing.adjusted p ≤
        terminalWeight p i1 i2 i3)
    (violation :
      1 + terminalCount i1 i2 i3 ≤
        state.balance - (trailing.raw : ℤ)) :
    False := by
  have hinvariant := trace.invariant
  have htail :=
    s2x_terminal_exit_transition p state.level state.balance
      trailing hinvariant
  have hmono :=
    s2xPotential.mono p no_terminal_certificate
  rw [potential_terminalWeight p i1 i2 i3] at hmono
  omega

end Msverify.K3.Q1

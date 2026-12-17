/-
# PC1DCombinatorics.lean — exact two-state PC1(d) induction

The designated exit is represented by the Boolean field of `PC1Gap`.
Its ordinary cost is `1+β`, but it incurs no additional open-thread
repair cost.  This file contains no finite enumeration.
-/
import Msverify.K3.Q1.S2XCombinatorics

namespace Msverify.K3.Q1

open RunCounts

/-- Exit block between two positive PC1D runs.  A valid whole trace uses
the designated exit at most once. -/
structure PC1Gap where
  thin : ℕ
  mid : ℕ
  star : Bool

namespace PC1Gap

variable (g : PC1Gap)

def raw : ℕ :=
  g.thin + 2 * g.mid + if g.star then 1 else 0

/-- Ordinary-frame exit cost:
thin costs one; mid and designated exits cost `1+β`. -/
noncomputable def ordinaryCost (p : Parameters) : ℝ :=
  g.thin + (1 + p.beta) * g.mid +
    if g.star then 1 + p.beta else 0

/-- Open-thread cost.  Every non-designated exit pays one additional
`β`; the designated exit pays none. -/
noncomputable def openCost (p : Parameters) : ℝ :=
  g.ordinaryCost p + p.beta * (g.thin + g.mid)

theorem ordinaryCost_nonneg (p : Parameters) :
    0 ≤ g.ordinaryCost p := by
  unfold ordinaryCost
  have hcoefficient : 0 ≤ 1 + p.beta := by linarith [p.beta_pos]
  cases g.star <;> simp <;> positivity

theorem openCost_nonneg (p : Parameters) :
    0 ≤ g.openCost p := by
  unfold openCost
  have hordinary := g.ordinaryCost_nonneg p
  have hcount : 0 ≤ (g.thin : ℝ) + g.mid := by positivity
  have hproduct :
      0 ≤ p.beta * ((g.thin : ℝ) + g.mid) :=
    mul_nonneg p.beta_nonneg hcount
  linarith

theorem raw_eq_one_no_star
    (hs : g.star = false) (hraw : g.raw = 1) :
    g.thin = 1 ∧ g.mid = 0 := by
  simp [raw, hs] at hraw
  omega

theorem costs_raw_one_no_star
    (p : Parameters) (hs : g.star = false) (hraw : g.raw = 1) :
    g.ordinaryCost p = 1 ∧ g.openCost p = 1 + p.beta := by
  obtain ⟨ht, hm⟩ := g.raw_eq_one_no_star hs hraw
  simp [ordinaryCost, openCost, hs, ht, hm]

theorem raw_eq_two_no_star
    (hs : g.star = false) (hraw : g.raw = 2) :
    (g.thin = 2 ∧ g.mid = 0) ∨
      (g.thin = 0 ∧ g.mid = 1) := by
  simp [raw, hs] at hraw
  omega

theorem costs_raw_two_no_star
    (p : Parameters) (hs : g.star = false) (hraw : g.raw = 2) :
    (g.ordinaryCost p = 2 ∧
      g.openCost p = 2 + 2 * p.beta) ∨
    (g.ordinaryCost p = 1 + p.beta ∧
      g.openCost p = 1 + 2 * p.beta) := by
  rcases g.raw_eq_two_no_star hs hraw with ⟨ht, hm⟩ | ⟨ht, hm⟩
  · left
    simp [ordinaryCost, openCost, hs, ht, hm]
    ring
  · right
    simp [ordinaryCost, openCost, hs, ht, hm]
    ring

theorem raw_eq_one_star
    (hs : g.star = true) (hraw : g.raw = 1) :
    g.thin = 0 ∧ g.mid = 0 := by
  simp [raw, hs] at hraw
  omega

theorem costs_raw_one_star
    (p : Parameters) (hs : g.star = true) (hraw : g.raw = 1) :
    g.ordinaryCost p = 1 + p.beta ∧
      g.openCost p = 1 + p.beta := by
  obtain ⟨ht, hm⟩ := g.raw_eq_one_star hs hraw
  simp [ordinaryCost, openCost, hs, ht, hm]

theorem raw_eq_two_star
    (hs : g.star = true) (hraw : g.raw = 2) :
    g.thin = 1 ∧ g.mid = 0 := by
  simp [raw, hs] at hraw
  omega

theorem costs_raw_two_star
    (p : Parameters) (hs : g.star = true) (hraw : g.raw = 2) :
    g.ordinaryCost p = 2 + p.beta ∧
      g.openCost p = 2 + 2 * p.beta := by
  obtain ⟨ht, hm⟩ := g.raw_eq_two_star hs hraw
  constructor <;> simp [ordinaryCost, openCost, hs, ht, hm] <;> ring

theorem raw_eq_zero (hraw : g.raw = 0) :
    g.thin = 0 ∧ g.mid = 0 ∧ g.star = false := by
  cases hs : g.star <;> simp [raw, hs] at hraw ⊢ <;> omega

theorem costs_raw_zero
    (p : Parameters) (hraw : g.raw = 0) :
    g.ordinaryCost p = 0 ∧ g.openCost p = 0 := by
  obtain ⟨ht, hm, hs⟩ := g.raw_eq_zero hraw
  simp [ordinaryCost, openCost, ht, hm, hs]

end PC1Gap

noncomputable def pc1L2 (p : Parameters) (starSeen : Bool) : ℝ :=
  if starSeen then 2 else 2 + p.beta

noncomputable def pc1L3 (p : Parameters) (starSeen : Bool) : ℝ :=
  if starSeen then 3 else 3 + p.beta

noncomputable def pc1Disjunction
    (p : Parameters) (starSeen : Bool) (L R : ℝ) : Prop :=
  if starSeen then
    3 + p.mu - p.beta ≤ L ∨ 3 + p.mu + p.beta ≤ R
  else
    3 + p.mu ≤ L ∨ 3 + p.mu + p.beta ≤ R

/-- Monotone form of the pre-star/post-star tables (12)--(15). -/
noncomputable def PC1Invariant
    (p : Parameters) (starSeen : Bool)
    (V : ℤ) (L R : ℝ) : Prop :=
  V ≤ 3 ∧
  (1 ≤ V → 1 ≤ L ∧ 1 + p.beta ≤ R) ∧
  (2 ≤ V → pc1L2 p starSeen ≤ L ∧ 2 + p.mu ≤ R) ∧
  (3 ≤ V →
    pc1L3 p starSeen ≤ L ∧
    3 + p.beta ≤ R ∧
    pc1Disjunction p starSeen L R)

theorem pc1Invariant_of_le_zero
    (p : Parameters) (starSeen : Bool)
    {V : ℤ} {L R : ℝ} (hV : V ≤ 0) :
    PC1Invariant p starSeen V L R := by
  unfold PC1Invariant
  constructor
  · omega
  constructor
  · omega
  constructor <;> omega

theorem pc1Invariant_of_one
    (p : Parameters) (starSeen : Bool)
    {V : ℤ} {L R : ℝ}
    (hV : V ≤ 1) (hL : 1 ≤ L) (hR : 1 + p.beta ≤ R) :
    PC1Invariant p starSeen V L R := by
  unfold PC1Invariant
  constructor
  · omega
  constructor
  · intro
    exact ⟨hL, hR⟩
  constructor <;> omega

theorem pc1Invariant_of_two
    (p : Parameters) (starSeen : Bool)
    {V : ℤ} {L R : ℝ}
    (hV : V ≤ 2)
    (hL : pc1L2 p starSeen ≤ L)
    (hR : 2 + p.mu ≤ R) :
    PC1Invariant p starSeen V L R := by
  unfold PC1Invariant
  constructor
  · omega
  constructor
  · intro
    constructor
    · cases starSeen <;> simp [pc1L2] at hL <;>
        linarith [p.beta_pos]
    · linarith [p.beta_le_mu]
  constructor
  · intro
    exact ⟨hL, hR⟩
  · omega

theorem pc1Invariant_of_three
    (p : Parameters) (starSeen : Bool)
    {V : ℤ} {L R : ℝ}
    (hV : V ≤ 3)
    (hL : pc1L3 p starSeen ≤ L)
    (hR : 3 + p.beta ≤ R)
    (hD : pc1Disjunction p starSeen L R) :
    PC1Invariant p starSeen V L R := by
  unfold PC1Invariant
  constructor
  · exact hV
  constructor
  · intro
    constructor
    · cases starSeen <;>
        simp [pc1L3] at hL <;>
        linarith [p.beta_pos]
    · linarith
  constructor
  · intro
    constructor
    · cases starSeen <;>
        simp [pc1L2, pc1L3] at hL ⊢ <;>
        linarith [p.beta_pos]
    · linarith [p.mu_le_alpha, p.alpha_lt_one, p.beta_pos]
  · intro
    exact ⟨hL, hR, hD⟩

/-- Reset lemma used whenever the old raw balance does not survive the
gap.  It uses only the new run's two exact score minima. -/
theorem pc1_reset_invariant
    (p : Parameters) (starSeen : Bool)
    (run : RunCounts) (V : ℤ) (L R : ℝ)
    (hpos : 0 < run.target)
    (htarget : run.target ≤ 3)
    (hV : V ≤ run.target)
    (hL : run.ordinaryScore p ≤ L)
    (hR : run.openScore p ≤ R) :
    PC1Invariant p starSeen V L R := by
  have hcases :
      run.target = 1 ∨ run.target = 2 ∨ run.target = 3 := by
    omega
  rcases hcases with hT | hT | hT
  · apply pc1Invariant_of_one p starSeen
    · omega
    · linarith [run.ordinaryScore_ge_one p hT]
    · linarith [run.openScore_ge_one_add_beta p hT]
  · apply pc1Invariant_of_two p starSeen
    · omega
    · cases starSeen <;> simp [pc1L2] <;>
        linarith [run.ordinaryScore_ge_two_add_beta p hT,
          p.beta_pos]
    · linarith [run.openScore_ge_two_add_mu p hT]
  · apply pc1Invariant_of_three p starSeen
    · omega
    · cases starSeen <;> simp [pc1L3] <;>
        linarith [run.ordinaryScore_ge_three_add_mu p hT,
          p.beta_le_mu, p.mu_pos]
    · linarith [run.openScore_gt_three_add_beta p hT]
    · cases starSeen
      · simp [pc1Disjunction]
        left
        linarith [run.ordinaryScore_ge_three_add_mu p hT]
      · simp [pc1Disjunction]
        left
        linarith [run.ordinaryScore_ge_three_add_mu p hT,
          p.beta_pos]

/-! ## Exact max-plus transition -/

structure PC1State where
  ordinary : ℝ
  openThread : ℝ
  balance : ℤ
  starSeen : Bool

noncomputable def pc1Step
    (p : Parameters) (state : PC1State)
    (gap : PC1Gap) (run : RunCounts) : PC1State :=
  ⟨max (run.ordinaryScore p)
      (state.ordinary - gap.ordinaryCost p + run.ordinaryScore p),
    max (run.openScore p)
      (max
        (state.ordinary - gap.ordinaryCost p + run.openScore p)
        (state.openThread - gap.openCost p + run.openScore p)),
    state.balance - (gap.raw : ℤ) + run.target,
    state.starSeen || gap.star⟩

theorem PC1Invariant.row_two
    {p : Parameters} {starSeen : Bool}
    {V : ℤ} {L R : ℝ}
    (h : PC1Invariant p starSeen V L R)
    (hV : 2 ≤ V) :
    pc1L2 p starSeen ≤ L ∧ 2 + p.mu ≤ R :=
  h.2.2.1 hV

theorem PC1Invariant.row_three
    {p : Parameters} {starSeen : Bool}
    {V : ℤ} {L R : ℝ}
    (h : PC1Invariant p starSeen V L R)
    (hV : 3 ≤ V) :
    pc1L3 p starSeen ≤ L ∧
      3 + p.beta ≤ R ∧
      pc1Disjunction p starSeen L R :=
  h.2.2.2 hV

/-- Q1-22: one exact PC1D transition.  `gap_admissible` is automatic
for a leading gap (old balance zero) and for every gap between distinct
positive runs (positive raw cost). -/
theorem pc1_transition
    (p : Parameters) (state : PC1State)
    (gap : PC1Gap) (run : RunCounts)
    (hinvariant :
      PC1Invariant p state.starSeen state.balance
        state.ordinary state.openThread)
    (hpos : 0 < run.target)
    (hunique :
      state.starSeen = false ∨ gap.star = false)
    (gap_admissible :
      1 ≤ gap.raw ∨ state.balance ≤ (gap.raw : ℤ))
    (no_ordinary_certificate :
      (pc1Step p state gap run).ordinary ≤ p.C) :
    PC1Invariant p (pc1Step p state gap run).starSeen
      (pc1Step p state gap run).balance
      (pc1Step p state gap run).ordinary
      (pc1Step p state gap run).openThread := by
  let q := run.ordinaryScore p
  let r := run.openScore p
  let L' := (pc1Step p state gap run).ordinary
  let R' := (pc1Step p state gap run).openThread
  let V' := (pc1Step p state gap run).balance
  let seen' := (pc1Step p state gap run).starSeen
  change PC1Invariant p seen' V' L' R'
  have hqL : q ≤ L' := by
    dsimp [q, L', pc1Step]
    exact le_max_left _ _
  have hLcont :
      state.ordinary - gap.ordinaryCost p + q ≤ L' := by
    dsimp [q, L', pc1Step]
    exact le_max_right _ _
  have hrR : r ≤ R' := by
    dsimp [r, R', pc1Step]
    exact le_max_left _ _
  have hRfromL :
      state.ordinary - gap.ordinaryCost p + r ≤ R' := by
    dsimp [r, R', pc1Step]
    exact (le_max_left _ _).trans (le_max_right _ _)
  have hRcont :
      state.openThread - gap.openCost p + r ≤ R' := by
    dsimp [r, R', pc1Step]
    exact (le_max_right _ _).trans (le_max_right _ _)
  have hqC : q ≤ p.C := hqL.trans no_ordinary_certificate
  have htarget : run.target ≤ 3 :=
    run.target_le_three_of_ordinaryScore_le_C p hqC
  by_cases hreset :
      state.balance ≤ (gap.raw : ℤ)
  · apply pc1_reset_invariant p seen' run V' L' R'
    · exact hpos
    · exact htarget
    · dsimp [V', pc1Step]
      omega
    · exact hqL
    · exact hrR
  · have hrawPos : 1 ≤ gap.raw := by
      rcases gap_admissible with hgap | hgap
      · exact hgap
      · exact (hreset hgap).elim
    have hstateBound := hinvariant.1
    have hcases :
        (state.balance = 2 ∧ gap.raw = 1) ∨
        (state.balance = 3 ∧ gap.raw = 1) ∨
        (state.balance = 3 ∧ gap.raw = 2) := by
      have hrawCast : (1 : ℤ) ≤ gap.raw := by
        exact_mod_cast hrawPos
      omega
    have htargetCases :
        run.target = 1 ∨ run.target = 2 ∨ run.target = 3 := by
      omega
    rcases hcases with hcase | hcase | hcase
    · obtain ⟨hV, hU⟩ := hcase
      -- old raw level two, one exit
      have hold := hinvariant.row_two (by omega)
      cases hseen : state.starSeen
      · simp [pc1L2, hseen] at hold
        cases hstar : gap.star
        · obtain ⟨hg, hG⟩ :=
            gap.costs_raw_one_no_star p hstar hU
          have hseen' : seen' = false := by
            simp [seen', pc1Step, hseen, hstar]
          rw [hg] at hLcont
          rw [hG] at hRcont
          rcases htargetCases with hT | hT | hT
          · have hq := run.ordinaryScore_ge_one p hT
            have hr := run.openScore_ge_one_add_beta p hT
            change 1 ≤ q at hq
            change 1 + p.beta ≤ r at hr
            rw [hseen']
            apply pc1Invariant_of_two p false
            · dsimp [V', pc1Step]
              omega
            · simp [pc1L2]
              linarith
            · linarith
          · have hq := run.ordinaryScore_ge_two_add_beta p hT
            have hr := run.openScore_ge_two_add_mu p hT
            change 2 + p.beta ≤ q at hq
            change 2 + p.mu ≤ r at hr
            rw [hseen']
            apply pc1Invariant_of_three p false
            · dsimp [V', pc1Step]
              omega
            · simp [pc1L3]
              linarith [p.beta_pos]
            · linarith [p.beta_le_mu]
            · simp [pc1Disjunction]
              left
              linarith [p.mu_le_two_beta]
          · have hq := run.ordinaryScore_ge_three_add_mu p hT
            change 3 + p.mu ≤ q at hq
            have hlarge : p.C < L' := by
              unfold Parameters.C
              linarith [p.mu_pos, p.alpha_lt_one]
            have hnocert : L' ≤ p.C := no_ordinary_certificate
            exact (not_lt_of_ge hnocert hlarge).elim
        · obtain ⟨hg, hG⟩ :=
            gap.costs_raw_one_star p hstar hU
          have hseen' : seen' = true := by
            simp [seen', pc1Step, hseen, hstar]
          rw [hg] at hLcont
          rw [hG] at hRcont
          rcases htargetCases with hT | hT | hT
          · have hq := run.ordinaryScore_ge_one p hT
            have hr := run.openScore_ge_one_add_beta p hT
            change 1 ≤ q at hq
            change 1 + p.beta ≤ r at hr
            rw [hseen']
            apply pc1Invariant_of_two p true
            · dsimp [V', pc1Step]
              omega
            · simp [pc1L2]
              linarith
            · linarith
          · have hq := run.ordinaryScore_ge_two_add_beta p hT
            have hr := run.openScore_ge_two_add_mu p hT
            change 2 + p.beta ≤ q at hq
            change 2 + p.mu ≤ r at hr
            rw [hseen']
            apply pc1Invariant_of_three p true
            · dsimp [V', pc1Step]
              omega
            · simp [pc1L3]
              linarith [p.beta_pos]
            · linarith [p.beta_le_mu]
            · simp [pc1Disjunction]
              left
              linarith [p.mu_le_two_beta]
          · have hq := run.ordinaryScore_ge_three_add_mu p hT
            change 3 + p.mu ≤ q at hq
            have hlarge : p.C < L' := by
              unfold Parameters.C
              linarith [p.beta_le_mu, p.alpha_lt_one]
            have hnocert : L' ≤ p.C := no_ordinary_certificate
            exact (not_lt_of_ge hnocert hlarge).elim
      · simp [pc1L2, hseen] at hold
        cases hstar : gap.star
        · obtain ⟨hg, hG⟩ :=
            gap.costs_raw_one_no_star p hstar hU
          have hseen' : seen' = true := by
            simp [seen', pc1Step, hseen, hstar]
          rw [hg] at hLcont
          rw [hG] at hRcont
          rcases htargetCases with hT | hT | hT
          · have hq := run.ordinaryScore_ge_one p hT
            have hr := run.openScore_ge_one_add_beta p hT
            change 1 ≤ q at hq
            change 1 + p.beta ≤ r at hr
            rw [hseen']
            apply pc1Invariant_of_two p true
            · dsimp [V', pc1Step]
              omega
            · simp [pc1L2]
              linarith
            · linarith
          · have hq := run.ordinaryScore_ge_two_add_beta p hT
            have hr := run.openScore_ge_two_add_mu p hT
            change 2 + p.beta ≤ q at hq
            change 2 + p.mu ≤ r at hr
            rw [hseen']
            apply pc1Invariant_of_three p true
            · dsimp [V', pc1Step]
              omega
            · simp [pc1L3]
              linarith [p.beta_pos]
            · linarith [p.beta_le_mu]
            · simp [pc1Disjunction]
              left
              linarith [p.mu_le_two_beta]
          · have hq := run.ordinaryScore_ge_three_add_mu p hT
            change 3 + p.mu ≤ q at hq
            have hlarge : p.C < L' := by
              unfold Parameters.C
              linarith [p.beta_le_mu, p.alpha_lt_one]
            have hnocert : L' ≤ p.C := no_ordinary_certificate
            exact (not_lt_of_ge hnocert hlarge).elim
        · rcases hunique with hfalse | hfalse <;> simp_all
    · obtain ⟨hV, hU⟩ := hcase
      -- old raw level three, one exit
      have hold := hinvariant.row_three (by omega)
      cases hseen : state.starSeen
      · simp [pc1L3, pc1Disjunction, hseen] at hold
        cases hstar : gap.star
        · obtain ⟨hg, hG⟩ :=
            gap.costs_raw_one_no_star p hstar hU
          have hseen' : seen' = false := by
            simp [seen', pc1Step, hseen, hstar]
          rw [hg] at hLcont
          rw [hG] at hRcont
          rcases htargetCases with hT | hT | hT
          · have hq := run.ordinaryScore_ge_one p hT
            have hr := run.openScore_ge_one_add_beta p hT
            change 1 ≤ q at hq
            change 1 + p.beta ≤ r at hr
            rw [hseen']
            apply pc1Invariant_of_three p false
            · dsimp [V', pc1Step]
              omega
            · simp [pc1L3]
              linarith
            · linarith
            · simp [pc1Disjunction]
              rcases hold.2.2 with hleft | hright
              · left
                linarith
              · right
                linarith
          · have hq := run.ordinaryScore_ge_two_add_beta p hT
            change 2 + p.beta ≤ q at hq
            have hlarge : p.C < L' := by
              unfold Parameters.C
              linarith [p.alpha_lt_one, p.beta_pos]
            have hnocert : L' ≤ p.C := no_ordinary_certificate
            exact (not_lt_of_ge hnocert hlarge).elim
          · have hq := run.ordinaryScore_ge_three_add_mu p hT
            change 3 + p.mu ≤ q at hq
            have hlarge : p.C < L' := by
              unfold Parameters.C
              linarith [p.alpha_lt_one, p.beta_lt_one, p.mu_pos]
            have hnocert : L' ≤ p.C := no_ordinary_certificate
            exact (not_lt_of_ge hnocert hlarge).elim
        · obtain ⟨hg, hG⟩ :=
            gap.costs_raw_one_star p hstar hU
          have hseen' : seen' = true := by
            simp [seen', pc1Step, hseen, hstar]
          rw [hg] at hLcont
          rw [hG] at hRcont
          rcases htargetCases with hT | hT | hT
          · have hq := run.ordinaryScore_ge_one p hT
            have hr := run.openScore_ge_one_add_beta p hT
            change 1 ≤ q at hq
            change 1 + p.beta ≤ r at hr
            rw [hseen']
            apply pc1Invariant_of_three p true
            · dsimp [V', pc1Step]
              omega
            · simp [pc1L3]
              linarith
            · linarith
            · simp [pc1Disjunction]
              rcases hold.2.2 with hleft | hright
              · left
                linarith
              · right
                linarith
          · have hq := run.ordinaryScore_ge_two_add_beta p hT
            change 2 + p.beta ≤ q at hq
            have hlarge : p.C < L' := by
              unfold Parameters.C
              linarith [p.alpha_lt_one]
            have hnocert : L' ≤ p.C := no_ordinary_certificate
            exact (not_lt_of_ge hnocert hlarge).elim
          · have hq := run.ordinaryScore_ge_three_add_mu p hT
            change 3 + p.mu ≤ q at hq
            have hlarge : p.C < L' := by
              unfold Parameters.C
              linarith [p.alpha_lt_one, p.beta_lt_one, p.mu_pos]
            have hnocert : L' ≤ p.C := no_ordinary_certificate
            exact (not_lt_of_ge hnocert hlarge).elim
      · simp [pc1L3, pc1Disjunction, hseen] at hold
        cases hstar : gap.star
        · obtain ⟨hg, hG⟩ :=
            gap.costs_raw_one_no_star p hstar hU
          have hseen' : seen' = true := by
            simp [seen', pc1Step, hseen, hstar]
          rw [hg] at hLcont
          rw [hG] at hRcont
          rcases htargetCases with hT | hT | hT
          · have hq := run.ordinaryScore_ge_one p hT
            have hr := run.openScore_ge_one_add_beta p hT
            change 1 ≤ q at hq
            change 1 + p.beta ≤ r at hr
            rw [hseen']
            apply pc1Invariant_of_three p true
            · dsimp [V', pc1Step]
              omega
            · simp [pc1L3]
              linarith
            · linarith
            · simp [pc1Disjunction]
              rcases hold.2.2 with hleft | hright
              · left
                linarith
              · right
                linarith
          · have hq := run.ordinaryScore_ge_two_add_beta p hT
            change 2 + p.beta ≤ q at hq
            have hlarge : p.C < L' := by
              unfold Parameters.C
              linarith [p.alpha_lt_one]
            have hnocert : L' ≤ p.C := no_ordinary_certificate
            exact (not_lt_of_ge hnocert hlarge).elim
          · have hq := run.ordinaryScore_ge_three_add_mu p hT
            change 3 + p.mu ≤ q at hq
            have hlarge : p.C < L' := by
              unfold Parameters.C
              linarith [p.alpha_lt_one, p.beta_lt_one, p.mu_pos]
            have hnocert : L' ≤ p.C := no_ordinary_certificate
            exact (not_lt_of_ge hnocert hlarge).elim
        · rcases hunique with hfalse | hfalse <;> simp_all
    · obtain ⟨hV, hU⟩ := hcase
      -- old raw level three, raw-cost-two gap
      have hold := hinvariant.row_three (by omega)
      cases hseen : state.starSeen
      · simp [pc1L3, pc1Disjunction, hseen] at hold
        cases hstar : gap.star
        · rcases gap.costs_raw_two_no_star p hstar hU with
            hcosts | hcosts
          · obtain ⟨hg, hG⟩ := hcosts
            have hseen' : seen' = false := by
              simp [seen', pc1Step, hseen, hstar]
            rw [hg] at hLcont hRfromL
            rw [hG] at hRcont
            rcases htargetCases with hT | hT | hT
            · have hq := run.ordinaryScore_ge_one p hT
              have hr := run.openScore_ge_one_add_beta p hT
              change 1 ≤ q at hq
              change 1 + p.beta ≤ r at hr
              rw [hseen']
              apply pc1Invariant_of_two p false
              · dsimp [V', pc1Step]
                omega
              · simp [pc1L2]
                linarith
              · rcases hold.2.2 with hleft | hright
                · linarith [hRfromL, p.beta_pos]
                · linarith [hRcont]
            · have hq := run.ordinaryScore_ge_two_add_beta p hT
              have hr := run.openScore_ge_two_add_mu p hT
              change 2 + p.beta ≤ q at hq
              change 2 + p.mu ≤ r at hr
              rw [hseen']
              apply pc1Invariant_of_three p false
              · dsimp [V', pc1Step]
                omega
              · simp [pc1L3]
                linarith [p.beta_pos]
              · linarith [hRfromL, p.beta_le_mu]
              · simp [pc1Disjunction]
                left
                linarith [p.mu_le_two_beta]
            · have hq := run.ordinaryScore_ge_three_add_mu p hT
              change 3 + p.mu ≤ q at hq
              have hlarge : p.C < L' := by
                unfold Parameters.C
                linarith [p.mu_pos, p.alpha_lt_one]
              have hnocert : L' ≤ p.C := no_ordinary_certificate
              exact (not_lt_of_ge hnocert hlarge).elim
          · obtain ⟨hg, hG⟩ := hcosts
            have hseen' : seen' = false := by
              simp [seen', pc1Step, hseen, hstar]
            rw [hg] at hLcont hRfromL
            rw [hG] at hRcont
            rcases htargetCases with hT | hT | hT
            · have hq := run.ordinaryScore_ge_one p hT
              have hr := run.openScore_ge_one_add_beta p hT
              change 1 ≤ q at hq
              change 1 + p.beta ≤ r at hr
              rw [hseen']
              apply pc1Invariant_of_two p false
              · dsimp [V', pc1Step]
                omega
              · simp [pc1L2]
                linarith [p.beta_lt_one]
              · linarith [hRcont, p.mu_le_alpha,
                  p.alpha_lt_one]
            · have hq := run.ordinaryScore_ge_two_add_beta p hT
              change 2 + p.beta ≤ q at hq
              have hlarge : p.C < L' := by
                unfold Parameters.C
                linarith [p.alpha_lt_one]
              have hnocert : L' ≤ p.C := no_ordinary_certificate
              exact (not_lt_of_ge hnocert hlarge).elim
            · have hq := run.ordinaryScore_ge_three_add_mu p hT
              change 3 + p.mu ≤ q at hq
              have hlarge : p.C < L' := by
                unfold Parameters.C
                linarith [p.alpha_lt_one, p.beta_lt_one,
                  p.mu_pos]
              have hnocert : L' ≤ p.C := no_ordinary_certificate
              exact (not_lt_of_ge hnocert hlarge).elim
        · obtain ⟨hg, hG⟩ :=
            gap.costs_raw_two_star p hstar hU
          have hseen' : seen' = true := by
            simp [seen', pc1Step, hseen, hstar]
          rw [hg] at hLcont hRfromL
          rw [hG] at hRcont
          rcases htargetCases with hT | hT | hT
          · have hq := run.ordinaryScore_ge_one p hT
            have hr := run.openScore_ge_one_add_beta p hT
            change 1 ≤ q at hq
            change 1 + p.beta ≤ r at hr
            rw [hseen']
            apply pc1Invariant_of_two p true
            · dsimp [V', pc1Step]
              omega
            · simp [pc1L2]
              linarith
            · rcases hold.2.2 with hleft | hright
              · linarith [hRfromL]
              · linarith [hRcont]
          · have hq := run.ordinaryScore_ge_two_add_beta p hT
            have hr := run.openScore_ge_two_add_mu p hT
            change 2 + p.beta ≤ q at hq
            change 2 + p.mu ≤ r at hr
            rw [hseen']
            apply pc1Invariant_of_three p true
            · dsimp [V', pc1Step]
              omega
            · simp [pc1L3]
              linarith [p.beta_pos]
            · linarith [hRfromL, p.beta_le_mu]
            · simp [pc1Disjunction]
              left
              linarith [p.mu_le_two_beta]
          · have hq := run.ordinaryScore_ge_three_add_mu p hT
            change 3 + p.mu ≤ q at hq
            have hlarge : p.C < L' := by
              unfold Parameters.C
              linarith [p.beta_le_mu, p.alpha_lt_one]
            have hnocert : L' ≤ p.C := no_ordinary_certificate
            exact (not_lt_of_ge hnocert hlarge).elim
      · simp [pc1L3, pc1Disjunction, hseen] at hold
        cases hstar : gap.star
        · rcases gap.costs_raw_two_no_star p hstar hU with
            hcosts | hcosts
          · obtain ⟨hg, hG⟩ := hcosts
            have hseen' : seen' = true := by
              simp [seen', pc1Step, hseen, hstar]
            rw [hg] at hLcont hRfromL
            rw [hG] at hRcont
            rcases htargetCases with hT | hT | hT
            · have hq := run.ordinaryScore_ge_one p hT
              have hr := run.openScore_ge_one_add_beta p hT
              change 1 ≤ q at hq
              change 1 + p.beta ≤ r at hr
              rw [hseen']
              apply pc1Invariant_of_two p true
              · dsimp [V', pc1Step]
                omega
              · simp [pc1L2]
                linarith
              · rcases hold.2.2 with hleft | hright
                · linarith [hRfromL]
                · linarith [hRcont]
            · have hq := run.ordinaryScore_ge_two_add_beta p hT
              have hr := run.openScore_ge_two_add_mu p hT
              change 2 + p.beta ≤ q at hq
              change 2 + p.mu ≤ r at hr
              rw [hseen']
              apply pc1Invariant_of_three p true
              · dsimp [V', pc1Step]
                omega
              · simp [pc1L3]
                linarith [p.beta_pos]
              · linarith [hRfromL, p.beta_le_mu]
              · simp [pc1Disjunction]
                left
                linarith [p.mu_le_two_beta]
            · have hq := run.ordinaryScore_ge_three_add_mu p hT
              change 3 + p.mu ≤ q at hq
              have hlarge : p.C < L' := by
                unfold Parameters.C
                linarith [p.beta_le_mu, p.alpha_lt_one]
              have hnocert : L' ≤ p.C := no_ordinary_certificate
              exact (not_lt_of_ge hnocert hlarge).elim
          · obtain ⟨hg, hG⟩ := hcosts
            have hseen' : seen' = true := by
              simp [seen', pc1Step, hseen, hstar]
            rw [hg] at hLcont hRfromL
            rw [hG] at hRcont
            rcases htargetCases with hT | hT | hT
            · have hq := run.ordinaryScore_ge_one p hT
              have hr := run.openScore_ge_one_add_beta p hT
              change 1 ≤ q at hq
              change 1 + p.beta ≤ r at hr
              rw [hseen']
              apply pc1Invariant_of_two p true
              · dsimp [V', pc1Step]
                omega
              · simp [pc1L2]
                linarith [p.beta_lt_one]
              · linarith [hRcont, p.mu_le_alpha,
                  p.alpha_lt_one]
            · have hq := run.ordinaryScore_ge_two_add_beta p hT
              have hr := run.openScore_ge_two_add_mu p hT
              change 2 + p.beta ≤ q at hq
              change 2 + p.mu ≤ r at hr
              rw [hseen']
              apply pc1Invariant_of_three p true
              · dsimp [V', pc1Step]
                omega
              · simp [pc1L3]
                linarith [p.beta_pos]
              · linarith [hRfromL, p.beta_le_mu,
                  p.beta_lt_one]
              · simp [pc1Disjunction]
                left
                linarith [p.mu_le_alpha, p.alpha_lt_one,
                  p.beta_pos]
            · have hq := run.ordinaryScore_ge_three_add_mu p hT
              change 3 + p.mu ≤ q at hq
              have hlarge : p.C < L' := by
                unfold Parameters.C
                linarith [p.beta_le_mu, p.alpha_lt_one,
                  p.beta_lt_one]
              have hnocert : L' ≤ p.C := no_ordinary_certificate
              exact (not_lt_of_ge hnocert hlarge).elim
        · rcases hunique with hfalse | hfalse <;> simp_all

/-! ## Arbitrary-length trace and terminal placements -/

noncomputable def pc1InitialState : PC1State :=
  ⟨0, 0, 0, false⟩

theorem pc1InitialState_invariant (p : Parameters) :
    PC1Invariant p pc1InitialState.starSeen
      pc1InitialState.balance pc1InitialState.ordinary
      pc1InitialState.openThread := by
  apply pc1Invariant_of_le_zero
  simp [pc1InitialState]

/-- An arbitrary finite PC1D run trace with at most one designated
exit and no ordinary prefix/internal certificate. -/
inductive PC1NoncertifyingTrace (p : Parameters) : PC1State → Prop
  | initial : PC1NoncertifyingTrace p pc1InitialState
  | step {state : PC1State}
      (prior : PC1NoncertifyingTrace p state)
      (gap : PC1Gap) (run : RunCounts)
      (run_positive : 0 < run.target)
      (unique_star :
        state.starSeen = false ∨ gap.star = false)
      (gap_admissible :
        1 ≤ gap.raw ∨ state.balance ≤ (gap.raw : ℤ))
      (no_ordinary_certificate :
        (pc1Step p state gap run).ordinary ≤ p.C) :
      PC1NoncertifyingTrace p (pc1Step p state gap run)

theorem PC1NoncertifyingTrace.invariant
    {p : Parameters} {state : PC1State}
    (trace : PC1NoncertifyingTrace p state) :
    PC1Invariant p state.starSeen state.balance
      state.ordinary state.openThread := by
  induction trace with
  | initial => exact pc1InitialState_invariant p
  | @step state prior gap run hpos hunique hadmissible hnocert ih =>
      exact pc1_transition p state gap run ih hpos hunique
        hadmissible hnocert

noncomputable def pc1ThreadBoundary
    (p : Parameters) (i1 i2 i3 : Bool) : ℝ :=
  terminalWeight p i1 i2 i3 + if i3 then p.beta else 0

theorem terminalWeight_eq_zero_of_count_zero
    (p : Parameters) (i1 i2 i3 : Bool)
    (hI : terminalCount i1 i2 i3 = 0) :
    terminalWeight p i1 i2 i3 = 0 := by
  cases i1 <;> cases i2 <;> cases i3 <;>
    simp [terminalCount] at hI <;>
    simp [terminalWeight]

theorem terminalWeight_lt_two_of_count_one
    (p : Parameters) (i1 i2 i3 : Bool)
    (hI : terminalCount i1 i2 i3 = 1) :
    terminalWeight p i1 i2 i3 < 2 := by
  cases i1 <;> cases i2 <;> cases i3 <;>
    simp [terminalCount] at hI <;>
    simp [terminalWeight] <;>
    linarith [p.alpha_lt_one, p.beta_lt_one]

theorem threadBoundary_lt_three_add_beta_of_count_two
    (p : Parameters) (i1 i2 i3 : Bool)
    (hI : terminalCount i1 i2 i3 = 2) :
    pc1ThreadBoundary p i1 i2 i3 < 3 + p.beta := by
  cases i1 <;> cases i2 <;> cases i3 <;>
    simp [terminalCount] at hI <;>
    simp [pc1ThreadBoundary, terminalWeight] <;>
    linarith [p.alpha_lt_one, p.beta_lt_one]

private theorem pc1_terminal_count_zero
    (p : Parameters) (state : PC1State)
    (hinvariant :
      PC1Invariant p state.starSeen state.balance
        state.ordinary state.openThread)
    (trailing : PC1Gap)
    (hunique :
      state.starSeen = false ∨ trailing.star = false)
    (hnoOrdinary :
      state.ordinary - trailing.ordinaryCost p ≤ 0)
    (hviolation :
      1 ≤ state.balance - (trailing.raw : ℤ)) :
    False := by
  have hVle := hinvariant.1
  have hUle : trailing.raw ≤ 2 := by
    have hcast : (trailing.raw : ℤ) ≤ 2 := by omega
    exact_mod_cast hcast
  have hUcases :
      trailing.raw = 0 ∨ trailing.raw = 1 ∨ trailing.raw = 2 := by
    omega
  rcases hUcases with hU | hU | hU
  · obtain ⟨hg, _⟩ := trailing.costs_raw_zero p hU
    have hrow := hinvariant.2.1 (by omega)
    rw [hg] at hnoOrdinary
    linarith
  · have hrow := hinvariant.row_two (by omega)
    cases hseen : state.starSeen
    · simp [pc1L2, hseen] at hrow
      cases hstar : trailing.star
      · obtain ⟨hg, _⟩ :=
          trailing.costs_raw_one_no_star p hstar hU
        rw [hg] at hnoOrdinary
        linarith [p.beta_pos]
      · obtain ⟨hg, _⟩ :=
          trailing.costs_raw_one_star p hstar hU
        rw [hg] at hnoOrdinary
        linarith
    · simp [pc1L2, hseen] at hrow
      cases hstar : trailing.star
      · obtain ⟨hg, _⟩ :=
          trailing.costs_raw_one_no_star p hstar hU
        rw [hg] at hnoOrdinary
        linarith
      · rcases hunique with hfalse | hfalse <;> simp_all
  · have hrow := hinvariant.row_three (by omega)
    cases hseen : state.starSeen
    · simp [pc1L3, pc1Disjunction, hseen] at hrow
      cases hstar : trailing.star
      · rcases trailing.costs_raw_two_no_star p hstar hU with
          ⟨hg, _⟩ | ⟨hg, _⟩
        · rw [hg] at hnoOrdinary
          linarith [p.beta_pos]
        · rw [hg] at hnoOrdinary
          linarith
      · obtain ⟨hg, _⟩ :=
          trailing.costs_raw_two_star p hstar hU
        rw [hg] at hnoOrdinary
        linarith
    · simp [pc1L3, pc1Disjunction, hseen] at hrow
      cases hstar : trailing.star
      · rcases trailing.costs_raw_two_no_star p hstar hU with
          ⟨hg, _⟩ | ⟨hg, _⟩
        · rw [hg] at hnoOrdinary
          linarith
        · rw [hg] at hnoOrdinary
          linarith [p.beta_lt_one]
      · rcases hunique with hfalse | hfalse <;> simp_all

private theorem pc1_terminal_count_one
    (p : Parameters) (state : PC1State)
    (hinvariant :
      PC1Invariant p state.starSeen state.balance
        state.ordinary state.openThread)
    (trailing : PC1Gap)
    (hunique :
      state.starSeen = false ∨ trailing.star = false)
    (boundary : ℝ) (hboundary : boundary < 2)
    (hnoOrdinary :
      state.ordinary - trailing.ordinaryCost p ≤ boundary)
    (hviolation :
      2 ≤ state.balance - (trailing.raw : ℤ)) :
    False := by
  have hVle := hinvariant.1
  have hUle : trailing.raw ≤ 1 := by
    have hcast : (trailing.raw : ℤ) ≤ 1 := by omega
    exact_mod_cast hcast
  have hUcases : trailing.raw = 0 ∨ trailing.raw = 1 := by
    omega
  rcases hUcases with hU | hU
  · obtain ⟨hg, _⟩ := trailing.costs_raw_zero p hU
    have hrow := hinvariant.row_two (by omega)
    cases hseen : state.starSeen <;>
      simp [pc1L2, hseen] at hrow
    · rw [hg] at hnoOrdinary
      linarith [p.beta_pos]
    · rw [hg] at hnoOrdinary
      linarith
  · have hrow := hinvariant.row_three (by omega)
    cases hseen : state.starSeen
    · simp [pc1L3, pc1Disjunction, hseen] at hrow
      cases hstar : trailing.star
      · obtain ⟨hg, _⟩ :=
          trailing.costs_raw_one_no_star p hstar hU
        rw [hg] at hnoOrdinary
        linarith [p.beta_pos]
      · obtain ⟨hg, _⟩ :=
          trailing.costs_raw_one_star p hstar hU
        rw [hg] at hnoOrdinary
        linarith
    · simp [pc1L3, pc1Disjunction, hseen] at hrow
      cases hstar : trailing.star
      · obtain ⟨hg, _⟩ :=
          trailing.costs_raw_one_no_star p hstar hU
        rw [hg] at hnoOrdinary
        linarith
      · rcases hunique with hfalse | hfalse <;> simp_all

private theorem pc1_terminal_count_two
    (p : Parameters) (state : PC1State)
    (hinvariant :
      PC1Invariant p state.starSeen state.balance
        state.ordinary state.openThread)
    (trailing : PC1Gap)
    (threadBoundary : ℝ)
    (hboundary : threadBoundary < 3 + p.beta)
    (hnoThread :
      state.openThread - trailing.openCost p ≤ threadBoundary)
    (hviolation :
      3 ≤ state.balance - (trailing.raw : ℤ)) :
    False := by
  have hVle := hinvariant.1
  have hU : trailing.raw = 0 := by
    have hcast : (trailing.raw : ℤ) = 0 := by omega
    exact_mod_cast hcast
  obtain ⟨_, hG⟩ := trailing.costs_raw_zero p hU
  have hrow := hinvariant.row_three (by omega)
  rw [hG] at hnoThread
  linarith

/-- Q1-23: all eight terminal placements and every compatible trailing
exit block contradict the exact PC1D violation count. -/
theorem pc1_terminal_placement_contradiction
    (p : Parameters) (i1 i2 i3 : Bool)
    (state : PC1State)
    (trace : PC1NoncertifyingTrace p state)
    (trailing : PC1Gap)
    (unique_star :
      state.starSeen = false ∨ trailing.star = false)
    (no_ordinary_terminal_certificate :
      state.ordinary - trailing.ordinaryCost p ≤
        terminalWeight p i1 i2 i3)
    (no_thread_terminal_certificate :
      state.openThread - trailing.openCost p ≤
        pc1ThreadBoundary p i1 i2 i3)
    (violation :
      1 + terminalCount i1 i2 i3 ≤
        state.balance - (trailing.raw : ℤ)) :
    False := by
  have hinvariant := trace.invariant
  have hI :
      terminalCount i1 i2 i3 = 0 ∨
      terminalCount i1 i2 i3 = 1 ∨
      terminalCount i1 i2 i3 = 2 ∨
      terminalCount i1 i2 i3 = 3 := by
    cases i1 <;> cases i2 <;> cases i3 <;>
      simp [terminalCount]
  rcases hI with hI | hI | hI | hI
  · have hweight :=
      terminalWeight_eq_zero_of_count_zero p i1 i2 i3 hI
    rw [hweight] at no_ordinary_terminal_certificate
    exact pc1_terminal_count_zero p state hinvariant trailing
      unique_star no_ordinary_terminal_certificate (by omega)
  · have hweight :=
      terminalWeight_lt_two_of_count_one p i1 i2 i3 hI
    exact pc1_terminal_count_one p state hinvariant trailing
      unique_star (terminalWeight p i1 i2 i3) hweight
      no_ordinary_terminal_certificate (by omega)
  · have hweight :=
      threadBoundary_lt_three_add_beta_of_count_two
        p i1 i2 i3 hI
    exact pc1_terminal_count_two p state hinvariant trailing
      (pc1ThreadBoundary p i1 i2 i3) hweight
      no_thread_terminal_certificate (by omega)
  · have hVle := hinvariant.1
    omega

end Msverify.K3.Q1

/-
A second proof of the PC1 transition and terminal argument.
The only nonreset split is by residual one or two.
-/
import Msverify.K3.Q1.Residual

namespace Msverify.K3.Q1.Residual

variable (p : Parameters)

noncomputable def fee (seen : Bool) : ℝ := if seen then p.beta else 0

theorem fee_bounds (seen : Bool) :
    0 ≤ fee p seen ∧ fee p seen ≤ p.beta := by
  cases seen <;> simp [fee, p.beta_nonneg]

theorem fee_add {seen star : Bool} (hu : seen = false ∨ star = false) :
    fee p (seen || star) = fee p seen + fee p star := by
  cases seen <;> cases star <;> simp_all [fee]

/-- Every mid saves 1−β in ordinary cost and 1 in open cost. -/
theorem cost_bounds (g : PC1Gap) :
    g.ordinaryCost p ≤ g.raw + fee p g.star ∧
    g.openCost p ≤ g.raw * (1 + p.beta) := by
  have hm : (0 : ℝ) ≤ g.mid := by positivity
  have hs := mul_nonneg hm p.one_sub_beta_pos.le
  cases he : g.star <;>
    simp [PC1Gap.raw, PC1Gap.ordinaryCost, PC1Gap.openCost, he, fee] <;>
    constructor <;> linarith

theorem row_L (s : PC1State)
    (hi : PC1Invariant p s.starSeen s.balance s.ordinary s.openThread)
    (hv : 2 ≤ s.balance) :
    (s.balance : ℝ) + p.beta - fee p s.starSeen ≤ s.ordinary := by
  have h := hi.1
  have hv' : s.balance = 2 ∨ s.balance = 3 := by omega
  rcases hv' with he | he
  · have hh := (hi.row_two hv).1
    cases ha : s.starSeen <;> simp [he,ha,pc1L2,fee] at hh ⊢ <;> linarith
  · have hh := (hi.row_three he.ge).1
    cases ha : s.starSeen <;> simp [he,ha,pc1L3,fee] at hh ⊢ <;> linarith

theorem carry_L (s : PC1State) (g : PC1Gap)
    (hi : PC1Invariant p s.starSeen s.balance s.ordinary s.openThread)
    (hu : s.starSeen = false ∨ g.star = false)
    (hv : 2 ≤ s.balance) :
    (s.balance : ℝ) - g.raw + p.beta - fee p (s.starSeen || g.star) ≤
      s.ordinary - g.ordinaryCost p := by
  rw [fee_add p hu]
  linarith [row_L p s hi hv, (cost_bounds p g).1]

/-- The old row-3 disjunction and row-2 open bound have a single
surviving form. Its second alternative uses d−2 in both cases. -/
theorem carry_choice (s : PC1State) (g : PC1Gap) (d : ℤ)
    (hi : PC1Invariant p s.starSeen s.balance s.ordinary s.openThread)
    (hu : s.starSeen = false ∨ g.star = false)
    (hg : 1 ≤ g.raw) (hd : s.balance - g.raw = d) (hp : 1 ≤ d) :
    (d : ℝ) + p.mu - fee p (s.starSeen || g.star) ≤ s.ordinary - g.ordinaryCost p ∨
    (d : ℝ) + p.mu + ((d : ℝ) - 2) * p.beta ≤ s.openThread - g.openCost p := by
  obtain ⟨hL,hR⟩ := cost_bounds p g
  have hc : (s.balance : ℝ) - g.raw = d := by exact_mod_cast hd
  have h3 := hi.1
  by_cases h : s.balance = 2
  · have h1 : g.raw = 1 := by omega
    have he : d = 1 := by omega
    right
    norm_num [he,h1] at hR ⊢
    linarith [(hi.row_two h.ge).2]
  have hV : s.balance = 3 := by omega
  have hn := (hi.row_three hV.ge).2.2
  have he : 3 + p.mu - fee p s.starSeen ≤ s.ordinary ∨
      3 + p.mu + p.beta ≤ s.openThread := by
    cases hs : s.starSeen <;> simpa [pc1Disjunction,fee,hs] using hn
  norm_num [hV] at hc
  rcases he with hl | hr
  · left
    rw [fee_add p hu]
    linarith
  · right
    rw [← hc]
    linarith

theorem pc_next (s : PC1State) (g : PC1Gap) (x : RunCounts)
    (hi : PC1Invariant p s.starSeen s.balance s.ordinary s.openThread)
    (hx : 0 < x.target)
    (hu : s.starSeen = false ∨ g.star = false)
    (ha : 1 ≤ g.raw ∨ s.balance ≤ (g.raw : ℤ))
    (hn : (pc1Step p s g x).ordinary ≤ p.C) :
    PC1Invariant p (pc1Step p s g x).starSeen (pc1Step p s g x).balance
      (pc1Step p s g x).ordinary (pc1Step p s g x).openThread := by
  let b := s.starSeen || g.star
  let L := (pc1Step p s g x).ordinary
  let R := (pc1Step p s g x).openThread
  let d : ℤ := s.balance - g.raw
  change PC1Invariant p b (d + x.target) L R
  have hq : x.ordinaryScore p ≤ L := le_max_left _ _
  have hr : x.openScore p ≤ R := le_max_left _ _
  have hP : s.ordinary - g.ordinaryCost p + x.ordinaryScore p ≤ L := le_max_right _ _
  have hQ : s.ordinary - g.ordinaryCost p + x.openScore p ≤ R :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hT : s.openThread - g.openCost p + x.openScore p ≤ R :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hxc := hq.trans hn
  by_cases hz : d ≤ 0
  · exact pc1_reset_invariant p b x _ L R hx (run_limit p x hxc) (by omega) hq hr
  have hv := hi.1
  have hg : 1 ≤ g.raw := by omega
  have hLow : (d : ℝ) + p.beta - fee p b ≤ s.ordinary - g.ordinaryCost p := by
    simpa only [d, b, Int.cast_sub, Int.cast_natCast] using carry_L p s g hi hu (by omega)
  have hChoice : (d : ℝ) + p.mu - fee p b ≤ s.ordinary - g.ordinaryCost p ∨
      (d : ℝ) + p.mu + ((d : ℝ) - 2) * p.beta ≤ s.openThread - g.openCost p :=
    carry_choice p s g d hi hu hg rfl (by omega)
  have hfee := (fee_bounds p b).2
  have hc : d + x.target ≤ 3 := by
    by_contra he
    have hb := boost p x hxc (by omega)
    have h4 : (4 : ℝ) ≤ (d : ℝ) + x.target :=
      by exact_mod_cast (show (4 : ℤ) ≤ d + x.target by omega)
    have hn' : L ≤ 3 + p.alpha + p.beta := hn
    linarith [p.alpha_lt_one]
  have h2 : pc1L2 p b = 2 + p.beta - fee p b := by
    cases b <;> simp [pc1L2,fee]
  have h3 : pc1L3 p b = 3 + p.beta - fee p b := by
    cases b <;> simp [pc1L3,fee]
  have hD : pc1Disjunction p b L R ↔
      3 + p.mu - fee p b ≤ L ∨ 3 + p.mu + p.beta ≤ R := by
    cases b <;> simp [pc1Disjunction,fee]
  by_cases ht : x.target = 2
  · have hd : d = 1 := by omega
    norm_num [hd] at hLow
    have hq2 := x.ordinaryScore_ge_two_add_beta p ht
    have hr2 := x.openScore_ge_two_add_mu p ht
    refine pc1Invariant_of_three p b hc ?_ ?_ ?_
    · rw [h3]; linarith [p.beta_pos]
    · linarith [p.beta_le_mu]
    · rw [hD]
      exact .inl (by linarith [p.mu_le_two_beta])
  have h1 : x.target = 1 := by omega
  have hq1 := x.ordinaryScore_ge_one p h1
  have hr1 := x.openScore_ge_one_add_beta p h1
  by_cases hd : d = 1
  · norm_num [hd] at hLow hChoice
    refine pc1Invariant_of_two p b (by omega) ?_ ?_
    · rw [h2]; linarith
    · rcases hChoice with h | h <;> linarith
  have hd2 : d = 2 := by omega
  norm_num [hd2] at hLow hChoice
  refine pc1Invariant_of_three p b hc ?_ ?_ ?_
  · rw [h3]; linarith
  · linarith
  · rw [hD]
    rcases hChoice with h | h
    · exact .inl (by linarith)
    · exact .inr (by linarith)

theorem pc_trace {s : PC1State} (h : PC1NoncertifyingTrace p s) :
    PC1Invariant p s.starSeen s.balance s.ordinary s.openThread := by
  induction h with
  | initial => exact pc1InitialState_invariant p
  | step _ g x hx hu ha hn ih => exact pc_next p _ g x ih hx hu ha hn

theorem terminal (s : PC1State) (g : PC1Gap) (i j k : Bool)
    (hi : PC1Invariant p s.starSeen s.balance s.ordinary s.openThread)
    (hu : s.starSeen = false ∨ g.star = false)
    (hL : s.ordinary - g.ordinaryCost p ≤ terminalWeight p i j k)
    (hR : s.openThread - g.openCost p ≤ pc1ThreadBoundary p i j k)
    (hv : 1 + terminalCount i j k ≤ s.balance - g.raw) : False := by
  have h0 : 0 ≤ terminalCount i j k := by
    cases i <;> cases j <;> cases k <;> simp [terminalCount]
  have h3 := hi.1
  by_cases h2 : terminalCount i j k = 2
  · have hz : g.raw = 0 := by omega
    rw [(g.costs_raw_zero p hz).2, sub_zero] at hR
    exact (threadBoundary_lt_three_add_beta_of_count_two p i j k h2).not_ge
      ((hi.row_three (by omega)).2.1.trans hR)
  have hD : (s.balance : ℝ) - g.raw ≤ terminalWeight p i j k := by
    by_cases hb : 2 ≤ s.balance
    · linarith [carry_L p s g hi hu hb,(fee_bounds p (s.starSeen || g.star)).2]
    · have hz : g.raw = 0 := by omega
      have h1 : s.balance = 1 := by omega
      rw [(g.costs_raw_zero p hz).1, sub_zero] at hL
      norm_num [hz,h1]
      exact (hi.2.1 h1.ge).1.trans hL
  have hv' : (1 : ℝ) + terminalCount i j k ≤ (s.balance : ℝ) - g.raw :=
    by exact_mod_cast hv
  have he : terminalCount i j k = 0 ∨ terminalCount i j k = 1 := by omega
  rcases he with he | he
  · norm_num [he] at hv'
    linarith [terminalWeight_eq_zero_of_count_zero p i j k he]
  · norm_num [he] at hv'
    linarith [terminalWeight_lt_two_of_count_one p i j k he]

theorem pc_impossible (m : PC1ScoreModel p) : False := by
  obtain ⟨s,hs⟩ := exists_pc1Execution p m.steps
  have vi := m.violation
  have hne : m.steps ≠ [] := by
    intro h
    have h0 : 0 ≤ terminalCount m.terminal1Inside m.terminal2Inside m.terminal3Inside := by
      unfold terminalCount
      split_ifs <;> omega
    simp [h,pc1RawIncrement] at vi
    omega
  apply terminal p s m.trailing m.terminal1Inside m.terminal2Inside m.terminal3Inside
    (pc_trace p (m.execution_trace hs ⟨[],by simp⟩))
  · rw [hs.starSeen]; exact m.trailing_unique
  · obtain ⟨h,_⟩ | ⟨l,u,h,hn,he⟩ := hs.ordinaryMeaning
    · exact (hne h).elim
    · rw [he]
      exact m.ordinary_terminal_bound ⟨l,h⟩ hn
  · obtain ⟨h,_⟩ | ⟨l,u,b,v,h,he⟩ := hs.openMeaning
    · exact (hne h).elim
    · rw [he]
      exact m.open_terminal_bound ⟨l,by simpa [List.append_assoc] using h⟩
  · rw [hs.balance]; exact vi

end Msverify.K3.Q1.Residual

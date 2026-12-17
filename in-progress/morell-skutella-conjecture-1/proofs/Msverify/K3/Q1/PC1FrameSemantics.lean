/-
# PC1FrameSemantics.lean — PC1(d) frame inequalities from grouped masses

The ordinary score is controlled by total normalized mass.  Once the
terminal group-3 thread is open, its score is controlled by

  total mass + β · group-3 mass.

The designated exit has zero group-3 mass, so its open gap costs no
extra `β`; ordinary exits do.  Conservation closes the two quantities
at `h` and `h + β i₃`, respectively.
-/
import Msverify.K3.Q1.PC1OrderedModel

namespace Msverify.K3.Q1

/-- One normalized PC1(d) mass block: a gap followed by a nonempty
positive-entry run. -/
structure PC1MassStep (p : Parameters) where
  gap : PC1Gap
  gapNet : ℝ
  gapThirdNet : ℝ
  ordinary_gap_le_net :
    -gap.ordinaryCost p ≤ gapNet
  open_gap_le_net :
    -gap.openCost p ≤ gapNet + p.beta * gapThirdNet
  entries : List (GroupedEntry p)
  entries_ne_nil : entries ≠ []
  group3_budget : GroupedRun.thirdMass entries ≤ 1

namespace PC1MassStep

noncomputable def ordered
    {p : Parameters} (step : PC1MassStep p) : PC1OrderedStep where
  gap := step.gap
  run := GroupedRun.counts step.entries
  run_positive :=
    GroupedRun.counts_target_pos step.entries_ne_nil

noncomputable def net
    {p : Parameters} (step : PC1MassStep p) : ℝ :=
  step.gapNet + GroupedRun.totalMass step.entries

noncomputable def thirdNet
    {p : Parameters} (step : PC1MassStep p) : ℝ :=
  step.gapThirdNet + GroupedRun.thirdMass step.entries

theorem ordinaryIncrement_lt_net
    {p : Parameters} (step : PC1MassStep p) :
    step.ordered.ordinaryIncrement p < step.net := by
  have hrun :=
    GroupedRun.ordinaryScore_lt_totalMass
      step.entries_ne_nil step.group3_budget
  unfold ordered PC1OrderedStep.ordinaryIncrement net
  linarith [step.ordinary_gap_le_net]

theorem openIncrement_lt_net_add_third
    {p : Parameters} (step : PC1MassStep p) :
    step.ordered.openIncrement p <
      step.net + p.beta * step.thirdNet := by
  have hrun :=
    GroupedRun.openScore_lt_total_add_third
      step.entries_ne_nil
  unfold ordered PC1OrderedStep.openIncrement net thirdNet
  linarith [step.open_gap_le_net]

theorem raw_ordered
    {p : Parameters} (step : PC1MassStep p) :
    step.ordered.rawIncrement =
      ((GroupedRun.counts step.entries).target : ℤ) -
        step.gap.raw := rfl

end PC1MassStep

noncomputable def pc1MassOrdinaryInternal
    {p : Parameters} : List (PC1MassStep p) → ℝ
  | [] => 0
  | first :: rest =>
      GroupedRun.totalMass first.entries +
        (rest.map PC1MassStep.net).sum

noncomputable def pc1MassOpenInternal
    {p : Parameters}
    (ordinaryBefore : List (PC1MassStep p))
    (openFirst : PC1MassStep p)
    (openAfter : List (PC1MassStep p)) : ℝ :=
  pc1MassOrdinaryInternal ordinaryBefore +
      (if ordinaryBefore = [] then 0 else openFirst.gapNet) +
    (GroupedRun.totalMass openFirst.entries +
      p.beta * GroupedRun.thirdMass openFirst.entries) +
    (openAfter.map (fun step =>
      step.net + p.beta * step.thirdNet)).sum

def pc1MassRawIncrement
    {p : Parameters} (steps : List (PC1MassStep p)) : ℤ :=
  (steps.map (fun step =>
    ((GroupedRun.counts step.entries).target : ℤ) -
      step.gap.raw)).sum

theorem pc1OrdinaryIncrementSum_le_mass
    {p : Parameters} (steps : List (PC1MassStep p)) :
    (steps.map (fun step =>
      step.ordered.ordinaryIncrement p)).sum ≤
      (steps.map PC1MassStep.net).sum := by
  induction steps with
  | nil => simp
  | cons step rest ih =>
      simp at ih ⊢
      exact add_le_add step.ordinaryIncrement_lt_net.le ih

theorem pc1OpenIncrementSum_le_mass
    {p : Parameters} (steps : List (PC1MassStep p)) :
    (steps.map (fun step =>
      step.ordered.openIncrement p)).sum ≤
      (steps.map (fun step =>
        step.net + p.beta * step.thirdNet)).sum := by
  induction steps with
  | nil => simp
  | cons step rest ih =>
      simp at ih ⊢
      exact add_le_add
        step.openIncrement_lt_net_add_third.le ih

theorem pc1OrdinaryInternal_lt_mass
    {p : Parameters} {steps : List (PC1MassStep p)}
    (hne : steps ≠ []) :
    pc1OrdinaryInternal p
        (steps.map PC1MassStep.ordered) <
      pc1MassOrdinaryInternal steps := by
  obtain ⟨first, rest, rfl⟩ :=
    List.exists_cons_of_ne_nil hne
  have hfirst :=
    GroupedRun.ordinaryScore_lt_totalMass
      first.entries_ne_nil first.group3_budget
  have hrest := pc1OrdinaryIncrementSum_le_mass rest
  have hsum := add_lt_add_of_lt_of_le hfirst hrest
  simpa [pc1OrdinaryInternal, pc1MassOrdinaryInternal,
    List.map_map, Function.comp_def, PC1MassStep.ordered] using hsum

theorem pc1OpenInternal_lt_mass
    {p : Parameters}
    (ordinaryBefore : List (PC1MassStep p))
    (openFirst : PC1MassStep p)
    (openAfter : List (PC1MassStep p)) :
    pc1OpenInternal p
        (ordinaryBefore.map PC1MassStep.ordered)
        openFirst.ordered
        (openAfter.map PC1MassStep.ordered) <
      pc1MassOpenInternal ordinaryBefore openFirst openAfter := by
  have hopen :=
    GroupedRun.openScore_lt_total_add_third
      openFirst.entries_ne_nil
  have hafter := pc1OpenIncrementSum_le_mass openAfter
  by_cases hempty : ordinaryBefore = []
  · subst ordinaryBefore
    have hsum := add_lt_add_of_lt_of_le hopen hafter
    simpa [pc1OpenInternal, pc1MassOpenInternal,
      pc1OrdinaryInternal, pc1MassOrdinaryInternal,
      List.map_map, Function.comp_def,
      PC1MassStep.ordered] using hsum
  · have hord := pc1OrdinaryInternal_lt_mass hempty
    have hgap := openFirst.ordinary_gap_le_net
    have hopen' :
        openFirst.ordered.run.openScore p <
          GroupedRun.totalMass openFirst.entries +
            p.beta * GroupedRun.thirdMass openFirst.entries := by
      simpa [PC1MassStep.ordered] using hopen
    have hafter' :
        ((openAfter.map PC1MassStep.ordered).map
          (PC1OrderedStep.openIncrement p)).sum ≤
        (openAfter.map (fun step =>
          step.net + p.beta * step.thirdNet)).sum := by
      simpa [List.map_map, Function.comp_def] using hafter
    calc
      pc1OpenInternal p
          (ordinaryBefore.map PC1MassStep.ordered)
          openFirst.ordered
          (openAfter.map PC1MassStep.ordered) =
        pc1OrdinaryInternal p
            (ordinaryBefore.map PC1MassStep.ordered) -
          openFirst.gap.ordinaryCost p +
          openFirst.ordered.run.openScore p +
          ((openAfter.map PC1MassStep.ordered).map
            (PC1OrderedStep.openIncrement p)).sum := by
              simp [pc1OpenInternal, hempty,
                PC1MassStep.ordered]
      _ < pc1MassOrdinaryInternal ordinaryBefore +
          openFirst.gapNet +
          (GroupedRun.totalMass openFirst.entries +
            p.beta * GroupedRun.thirdMass openFirst.entries) +
          (openAfter.map (fun step =>
            step.net + p.beta * step.thirdNet)).sum := by
              linarith
      _ = pc1MassOpenInternal
          ordinaryBefore openFirst openAfter := by
            simp [pc1MassOpenInternal, hempty]

theorem pc1RawIncrement_map
    {p : Parameters} (steps : List (PC1MassStep p)) :
    pc1RawIncrement (steps.map PC1MassStep.ordered) =
      pc1MassRawIncrement steps := by
  induction steps with
  | nil => simp [pc1RawIncrement, pc1MassRawIncrement]
  | cons step rest ih =>
      simp [pc1RawIncrement, pc1MassRawIncrement] at ih ⊢
      rw [step.raw_ordered, ih]

/-- The normalized grouped-mass PC1D relaxation.  Its frame assumptions
are prefix/conservation net-mass inequalities; no score bound or
recurrence invariant is assumed. -/
structure PC1MassModel (p : Parameters) where
  terminal1Inside : Bool
  terminal2Inside : Bool
  terminal3Inside : Bool
  steps : List (PC1MassStep p)
  trailing : PC1Gap
  trailingNet : ℝ
  trailingThirdNet : ℝ
  trailing_ordinary_le :
    -trailing.ordinaryCost p ≤ trailingNet
  trailing_open_le :
    -trailing.openCost p ≤
      trailingNet + p.beta * trailingThirdNet
  separated :
    ∀ {before step after},
      steps = before ++ step :: after →
      before ≠ [] →
      1 ≤ step.gap.raw
  unique_star :
    ∀ {before step after},
      steps = before ++ step :: after →
      pc1StarSeen (before.map PC1MassStep.ordered) = false ∨
        step.gap.star = false
  trailing_unique :
    pc1StarSeen (steps.map PC1MassStep.ordered) = false ∨
      trailing.star = false
  ordinary_net_bound :
    ∀ {segment},
      ListInfix segment steps →
      segment ≠ [] →
      pc1MassOrdinaryInternal segment ≤ p.C
  ordinary_terminal_net_bound :
    ∀ {suffix},
      ListSuffix suffix steps →
      suffix ≠ [] →
      pc1MassOrdinaryInternal suffix + trailingNet ≤
        terminalWeight p terminal1Inside terminal2Inside
          terminal3Inside
  open_terminal_net_bound :
    ∀ {before openFirst after},
      ListSuffix (before ++ openFirst :: after) steps →
      pc1MassOpenInternal before openFirst after +
          trailingNet + p.beta * trailingThirdNet ≤
        pc1ThreadBoundary p terminal1Inside terminal2Inside
          terminal3Inside
  violation :
    1 + terminalCount terminal1Inside terminal2Inside
        terminal3Inside ≤
      pc1MassRawIncrement steps - (trailing.raw : ℤ)

/-- Q1-21/Q1-21a: grouped PC1D masses imply the exact ordinary and
terminal-thread score model. -/
noncomputable def PC1MassModel.toScoreModel
    {p : Parameters} (model : PC1MassModel p) :
    PC1ScoreModel p where
  terminal1Inside := model.terminal1Inside
  terminal2Inside := model.terminal2Inside
  terminal3Inside := model.terminal3Inside
  steps := model.steps.map PC1MassStep.ordered
  trailing := model.trailing
  separated := by
    intro before step after hsplit hbefore
    obtain ⟨before', actual, after', hfull, hbeforeMap,
      hactual, _⟩ :=
      ListMapping.cons_split_preimage PC1MassStep.ordered hsplit
    have hbefore' : before' ≠ [] := by
      intro hzero
      simp [hzero] at hbeforeMap
      exact hbefore hbeforeMap
    rw [← hactual]
    simpa [PC1MassStep.ordered] using
      model.separated hfull hbefore'
  unique_star := by
    intro before step after hsplit
    obtain ⟨before', actual, after', hfull, hbeforeMap,
      hactual, _⟩ :=
      ListMapping.cons_split_preimage PC1MassStep.ordered hsplit
    rw [hbeforeMap, ← hactual]
    simpa [PC1MassStep.ordered] using
      model.unique_star hfull
  trailing_unique := model.trailing_unique
  ordinary_bound := by
    intro segment hsegment hne
    obtain ⟨actual, hactualInfix, hsegmentMap⟩ :=
      ListMapping.infix_preimage PC1MassStep.ordered hsegment
    have hactualNe : actual ≠ [] := by
      intro hzero
      simp [hzero] at hsegmentMap
      exact hne hsegmentMap
    rw [hsegmentMap]
    exact (pc1OrdinaryInternal_lt_mass hactualNe).le.trans
      (model.ordinary_net_bound hactualInfix hactualNe)
  ordinary_terminal_bound := by
    intro suffix hsuffix hne
    obtain ⟨actual, hactualSuffix, hsuffixMap⟩ :=
      ListMapping.suffix_preimage PC1MassStep.ordered hsuffix
    have hactualNe : actual ≠ [] := by
      intro hzero
      simp [hzero] at hsuffixMap
      exact hne hsuffixMap
    rw [hsuffixMap]
    have hscore := pc1OrdinaryInternal_lt_mass hactualNe
    linarith [model.ordinary_terminal_net_bound
      hactualSuffix hactualNe, model.trailing_ordinary_le]
  open_terminal_bound := by
    intro before openFirst after hsuffix
    obtain ⟨actualSuffix, hactualSuffix, hsuffixMap⟩ :=
      ListMapping.suffix_preimage PC1MassStep.ordered hsuffix
    obtain ⟨actualBefore, actualFirst, actualAfter,
      hfull, hbeforeMap, hfirstMap, hafterMap⟩ :=
      ListMapping.cons_split_preimage PC1MassStep.ordered
        hsuffixMap.symm
    rw [hbeforeMap, ← hfirstMap, hafterMap]
    have hmassSuffix :
        ListSuffix
          (actualBefore ++ actualFirst :: actualAfter)
          model.steps := by
      rw [← hfull]
      exact hactualSuffix
    have hscore :=
      pc1OpenInternal_lt_mass
        actualBefore actualFirst actualAfter
    linarith [model.open_terminal_net_bound hmassSuffix,
      model.trailing_open_le]
  violation := by
    rw [pc1RawIncrement_map]
    exact model.violation

/-- Full grouped PC1D ordered-mass infeasibility. -/
theorem PC1MassModel.infeasible
    {p : Parameters} (model : PC1MassModel p) : False :=
  model.toScoreModel.infeasible

end Msverify.K3.Q1

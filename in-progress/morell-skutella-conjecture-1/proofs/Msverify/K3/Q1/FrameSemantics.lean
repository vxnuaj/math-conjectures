/-
# FrameSemantics.lean — Q1 frame inequalities from grouped masses

This module is the semantic bridge between the grouped ordered rows and
the score theorem.  A mass step contains one gap followed by one
nonempty positive-entry run.  The run comparison `q < run mass` uses
`CertificateAlgebra`. The bound `- adjusted-gap-cost ≤ gap net mass`
is a field of `S2XMassStep`. `WordSemantics` supplies it using
`S2XExitMass.aggregate_score_le_net`.

Prefix crossing and conservation appear only as explicit net-mass
inequalities.  Summing the local inequalities derives every score frame
required by `S2XScoreModel`; none of those score bounds is assumed.
-/
import Msverify.K3.Q1.OrderedModel

namespace Msverify.K3.Q1

namespace ListMapping

theorem prefix_preimage
    {α β : Type*} (f : α → β)
    {xs : List β} {ys : List α}
    (h : ListPrefix xs (ys.map f)) :
    ∃ pre, ListPrefix pre ys ∧ xs = pre.map f := by
  obtain ⟨tail, hmap⟩ := h
  let n := xs.length
  refine ⟨ys.take n, ⟨ys.drop n, (List.take_append_drop n ys).symm⟩, ?_⟩
  have htaken := congrArg (List.take n) hmap
  simpa [n, List.map_take] using htaken.symm

theorem suffix_preimage
    {α β : Type*} (f : α → β)
    {xs : List β} {ys : List α}
    (h : ListSuffix xs (ys.map f)) :
    ∃ suf, ListSuffix suf ys ∧ xs = suf.map f := by
  obtain ⟨left, hmap⟩ := h
  let n := left.length
  refine ⟨ys.drop n, ⟨ys.take n, ?_⟩, ?_⟩
  · exact (List.take_append_drop n ys).symm
  · have hdropped := congrArg (List.drop n) hmap
    simpa [n, List.map_drop] using hdropped.symm

theorem infix_preimage
    {α β : Type*} (f : α → β)
    {xs : List β} {ys : List α}
    (h : ListInfix xs (ys.map f)) :
    ∃ mid, ListInfix mid ys ∧ xs = mid.map f := by
  obtain ⟨left, right, hmap⟩ := h
  let n := left.length
  let m := xs.length
  let mid := (ys.drop n).take m
  refine ⟨mid, ?_, ?_⟩
  · refine ⟨ys.take n, ys.drop (n + m), ?_⟩
    calc
      ys = ys.take n ++ ys.drop n :=
        (List.take_append_drop n ys).symm
      _ = ys.take n ++
          ((ys.drop n).take m ++ ys.drop (n + m)) := by
        rw [List.drop_take_append_drop]
      _ = ys.take n ++ mid ++ ys.drop (n + m) := by
        simp [mid, List.append_assoc]
  · have hdropped := congrArg (List.drop n) hmap
    have htaken := congrArg (List.take m) hdropped
    simpa [n, m, mid, List.map_drop, List.map_take] using htaken.symm

/-- Pull a distinguished mapped element and its entire preceding block
back through `List.map`.  This structural lemma avoids any appeal to
indices and records the exact source-list decomposition. -/
theorem cons_split_preimage
    {α β : Type*} (f : α → β)
    {ys : List α} {before after : List β} {x : β}
    (h : ys.map f = before ++ x :: after) :
    ∃ before' y after',
      ys = before' ++ y :: after' ∧
      before = before'.map f ∧
      f y = x ∧
      after = after'.map f := by
  induction before generalizing ys with
  | nil =>
      cases ys with
      | nil => simp at h
      | cons y ys =>
          simp only [List.map_cons, List.nil_append,
            List.cons.injEq] at h
          exact ⟨[], y, ys, rfl, rfl, h.1, h.2.symm⟩
  | cons b before ih =>
      cases ys with
      | nil => simp at h
      | cons y ys =>
          simp only [List.map_cons, List.cons_append,
            List.cons.injEq] at h
          obtain ⟨hhead, htail⟩ := h
          obtain ⟨before', z, after', hys, hbefore, hz, hafter⟩ :=
            ih htail
          refine ⟨y :: before', z, after', ?_, ?_, hz, hafter⟩
          · simp [hys]
          · simp [hhead, hbefore]

end ListMapping

/-- One normalized S2X mass block: a gap followed by a nonempty positive
entry-run.  `gapNet` is entering mass minus exiting mass in the gap;
zero-target entries between exits may be included and only improve it. -/
structure S2XMassStep (p : Parameters) where
  gap : S2XGap
  gapNet : ℝ
  gap_score_le_net : -gap.adjusted p ≤ gapNet
  entries : List (GroupedEntry p)
  entries_ne_nil : entries ≠ []
  group3_budget : GroupedRun.thirdMass entries ≤ 1

namespace S2XMassStep

noncomputable def ordered
    {p : Parameters} (step : S2XMassStep p) : S2XOrderedStep where
  gap := step.gap
  run := GroupedRun.counts step.entries
  run_positive := GroupedRun.counts_target_pos step.entries_ne_nil

noncomputable def net
    {p : Parameters} (step : S2XMassStep p) : ℝ :=
  step.gapNet + GroupedRun.totalMass step.entries

theorem increment_lt_net
    {p : Parameters} (step : S2XMassStep p) :
    (step.ordered.increment p) < step.net := by
  have hrun :=
    GroupedRun.ordinaryScore_lt_totalMass
      step.entries_ne_nil step.group3_budget
  unfold ordered S2XOrderedStep.increment net
  linarith [step.gap_score_le_net]

theorem raw_ordered
    {p : Parameters} (step : S2XMassStep p) :
    step.ordered.rawIncrement =
      ((GroupedRun.counts step.entries).target : ℤ) -
        step.gap.raw := rfl

end S2XMassStep

noncomputable def s2xMassPrefixNet
    {p : Parameters} (steps : List (S2XMassStep p)) : ℝ :=
  (steps.map S2XMassStep.net).sum

noncomputable def s2xMassInternalNet
    {p : Parameters} : List (S2XMassStep p) → ℝ
  | [] => 0
  | first :: rest =>
      GroupedRun.totalMass first.entries +
        (rest.map S2XMassStep.net).sum

def s2xMassRawIncrement
    {p : Parameters} (steps : List (S2XMassStep p)) : ℤ :=
  (steps.map (fun step =>
    ((GroupedRun.counts step.entries).target : ℤ) -
      step.gap.raw)).sum

theorem s2xPrefixScore_le_massNet
    {p : Parameters} (steps : List (S2XMassStep p)) :
    s2xPrefixScore p (steps.map S2XMassStep.ordered) ≤
      s2xMassPrefixNet steps := by
  induction steps with
  | nil => simp [s2xPrefixScore, s2xMassPrefixNet]
  | cons step rest ih =>
      simp [s2xPrefixScore, s2xMassPrefixNet] at ih ⊢
      exact add_le_add step.increment_lt_net.le ih

theorem s2xInternalScore_le_massNet
    {p : Parameters} (steps : List (S2XMassStep p)) :
    s2xInternalScore p (steps.map S2XMassStep.ordered) ≤
      s2xMassInternalNet steps := by
  cases steps with
  | nil => simp [s2xInternalScore, s2xMassInternalNet]
  | cons first rest =>
      have hfirst :=
        GroupedRun.ordinaryScore_lt_totalMass
          first.entries_ne_nil first.group3_budget
      have hrest := s2xPrefixScore_le_massNet rest
      simp [s2xInternalScore, s2xMassInternalNet,
        s2xPrefixScore, s2xMassPrefixNet] at hrest ⊢
      exact add_le_add hfirst.le hrest

theorem s2xRawIncrement_map
    {p : Parameters} (steps : List (S2XMassStep p)) :
    s2xRawIncrement (steps.map S2XMassStep.ordered) =
      s2xMassRawIncrement steps := by
  unfold s2xRawIncrement s2xMassRawIncrement
  rw [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro step hstep
  exact step.raw_ordered

/-- The exact normalized mass relaxation supplied by grouped PRE and
conservation.  Unlike `S2XScoreModel`, it assumes no score inequality. -/
structure S2XMassModel (p : Parameters) where
  sourceInside : Bool
  terminal1Inside : Bool
  terminal2Inside : Bool
  terminal3Inside : Bool
  steps : List (S2XMassStep p)
  trailing : S2XGap
  trailingNet : ℝ
  trailing_score_le_net : -trailing.adjusted p ≤ trailingNet
  separated :
    ∀ {before step after},
      steps = before ++ step :: after →
      before ≠ [] →
      1 ≤ step.gap.raw
  prefix_net_bound :
    ∀ {pref},
      ListPrefix pref steps →
      sourceLevel p sourceInside + s2xMassPrefixNet pref ≤ p.C
  internal_net_bound :
    ∀ {segment},
      ListInfix segment steps →
      segment ≠ [] →
      s2xMassInternalNet segment ≤ p.C
  global_net_bound :
    sourceLevel p sourceInside +
        s2xMassPrefixNet steps + trailingNet ≤
      terminalWeight p terminal1Inside terminal2Inside terminal3Inside
  suffix_net_bound :
    ∀ {suffix},
      ListSuffix suffix steps →
      suffix ≠ [] →
      s2xMassInternalNet suffix + trailingNet ≤
        terminalWeight p terminal1Inside terminal2Inside terminal3Inside
  violation :
    1 + terminalCount terminal1Inside terminal2Inside terminal3Inside ≤
      sourceBalance sourceInside + s2xMassRawIncrement steps -
        (trailing.raw : ℤ)

/-- Q1-02/Q1-15/Q1-18: grouped mass rows imply every exact score frame. -/
noncomputable def S2XMassModel.toScoreModel
    {p : Parameters} (model : S2XMassModel p) : S2XScoreModel p where
  sourceInside := model.sourceInside
  terminal1Inside := model.terminal1Inside
  terminal2Inside := model.terminal2Inside
  terminal3Inside := model.terminal3Inside
  steps := model.steps.map S2XMassStep.ordered
  trailing := model.trailing
  separated := by
    intro before step after hsplit hbefore
    obtain ⟨before', actual, after', hfull, hbeforeMap,
      hactual, _⟩ :=
      ListMapping.cons_split_preimage S2XMassStep.ordered hsplit
    have hbefore' : before' ≠ [] := by
      intro hzero
      simp [hzero] at hbeforeMap
      exact hbefore hbeforeMap
    rw [← hactual]
    simpa [S2XMassStep.ordered] using
      model.separated hfull hbefore'
  prefix_bound := by
    intro pref hpref
    obtain ⟨actual, hactualPrefix, hprefMap⟩ :=
      ListMapping.prefix_preimage S2XMassStep.ordered hpref
    rw [hprefMap]
    have hscore := s2xPrefixScore_le_massNet actual
    have hnet := model.prefix_net_bound hactualPrefix
    linarith
  internal_bound := by
    intro segment hsegment hne
    obtain ⟨actual, hactualInfix, hsegmentMap⟩ :=
      ListMapping.infix_preimage S2XMassStep.ordered hsegment
    have hactualNe : actual ≠ [] := by
      intro hzero
      simp [hzero] at hsegmentMap
      exact hne hsegmentMap
    rw [hsegmentMap]
    exact (s2xInternalScore_le_massNet actual).trans
      (model.internal_net_bound hactualInfix hactualNe)
  global_bound := by
    have hscore := s2xPrefixScore_le_massNet model.steps
    linarith [model.trailing_score_le_net,
      model.global_net_bound]
  suffix_bound := by
    intro suffix hsuffix hne
    obtain ⟨actual, hactualSuffix, hsuffixMap⟩ :=
      ListMapping.suffix_preimage S2XMassStep.ordered hsuffix
    have hactualNe : actual ≠ [] := by
      intro hzero
      simp [hzero] at hsuffixMap
      exact hne hsuffixMap
    rw [hsuffixMap]
    have hscore := s2xInternalScore_le_massNet actual
    linarith [model.trailing_score_le_net,
      model.suffix_net_bound hactualSuffix hactualNe]
  violation := by
    rw [s2xRawIncrement_map]
    exact model.violation

/-- Full S2X ordered-mass infeasibility. -/
theorem S2XMassModel.infeasible
    {p : Parameters} (model : S2XMassModel p) :
    False :=
  model.toScoreModel.infeasible

end Msverify.K3.Q1

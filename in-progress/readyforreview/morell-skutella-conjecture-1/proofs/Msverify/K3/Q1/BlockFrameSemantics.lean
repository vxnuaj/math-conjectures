/-
# BlockFrameSemantics.lean — lossless run blocks imply the S2X model

`RunCompression` produces ordinary, proof-independent blocks.  This file
keeps the group-3 budget as a model-level theorem for every actual block,
avoiding any proof-dependent encoding of the compressed list.
-/
import Msverify.K3.Q1.GraphFrames

namespace Msverify.K3.Q1

namespace GroupedRun

theorem counts_target_eq_sum {p : Parameters}
    (entries : List (GroupedEntry p)) :
    ((counts entries).target : ℤ) =
      (entries.map
        (fun entry => (entry.kind.target : ℤ))).sum := by
  induction entries with
  | nil =>
      simp [counts, RunCounts.target]
  | cons entry rest ih =>
      cases hkind : entry.kind <;>
        simp [counts, RunCounts.target, EntryKind.target,
          hkind] at ih ⊢ <;>
        omega

end GroupedRun

namespace S2XRetained

noncomputable def blockOrdered {p : Parameters}
    (block : RunBlock (GroupedEntry p) (S2XExitMass p)) :
    S2XOrderedStep where
  gap := S2XExitMass.aggregateGap block.gap
  run := GroupedRun.counts block.entries
  run_positive :=
    GroupedRun.counts_target_pos block.entries_ne_nil

theorem block_increment_lt_net {p : Parameters}
    (block : RunBlock (GroupedEntry p) (S2XExitMass p))
    (hbudget : GroupedRun.thirdMass block.entries ≤ 1) :
    (blockOrdered block).increment p < blockNet block := by
  exact
    (blockToMassStep block hbudget).increment_lt_net

theorem block_raw_ordered {p : Parameters}
    (block : RunBlock (GroupedEntry p) (S2XExitMass p)) :
    (blockOrdered block).rawIncrement = blockRaw block := by
  unfold blockOrdered S2XOrderedStep.rawIncrement blockRaw
  rw [GroupedRun.counts_target_eq_sum]

end S2XRetained

theorem s2xBlockPrefixScore_le_net
    {p : Parameters}
    (blocks : List
      (RunBlock (GroupedEntry p) (S2XExitMass p)))
    (hbudget :
      ∀ block ∈ blocks,
        GroupedRun.thirdMass block.entries ≤ 1) :
    s2xPrefixScore p
        (blocks.map S2XRetained.blockOrdered) ≤
      (blocks.map S2XRetained.blockNet).sum := by
  induction blocks with
  | nil => simp [s2xPrefixScore]
  | cons block rest ih =>
      have hblock := hbudget block (by simp)
      have hrest :
          ∀ b ∈ rest,
            GroupedRun.thirdMass b.entries ≤ 1 := by
        intro b hb
        exact hbudget b (by simp [hb])
      specialize ih hrest
      simp only [List.map_cons, List.sum_cons]
      unfold s2xPrefixScore
      rw [List.map_cons, List.sum_cons]
      exact add_le_add
        (S2XRetained.block_increment_lt_net
          block hblock).le ih

theorem s2xBlockInternalScore_le_net
    {p : Parameters}
    (blocks : List
      (RunBlock (GroupedEntry p) (S2XExitMass p)))
    (hbudget :
      ∀ block ∈ blocks,
        GroupedRun.thirdMass block.entries ≤ 1) :
    s2xInternalScore p
        (blocks.map S2XRetained.blockOrdered) ≤
      S2XRetained.internalNet blocks := by
  cases blocks with
  | nil => simp [s2xInternalScore, S2XRetained.internalNet]
  | cons first rest =>
      have hfirst := hbudget first (by simp)
      have hrest :
          ∀ b ∈ rest,
            GroupedRun.thirdMass b.entries ≤ 1 := by
        intro b hb
        exact hbudget b (by simp [hb])
      have htail :=
        s2xBlockPrefixScore_le_net rest hrest
      have hfirstMass :=
        GroupedRun.ordinaryScore_lt_totalMass
          first.entries_ne_nil hfirst
      simp only [List.map_cons]
      unfold s2xInternalScore S2XRetained.internalNet
      exact add_le_add hfirstMass.le htail

theorem s2xBlockRaw_map
    {p : Parameters}
    (blocks : List
      (RunBlock (GroupedEntry p) (S2XExitMass p))) :
    s2xRawIncrement
        (blocks.map S2XRetained.blockOrdered) =
      (blocks.map S2XRetained.blockRaw).sum := by
  unfold s2xRawIncrement
  rw [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro block _
  exact S2XRetained.block_raw_ordered block

/-- The exact block-level mass relaxation emitted by graph-word
compression.  Every field is a semantic mass statement, not a score
certificate. -/
structure S2XBlockMassModel (p : Parameters) where
  sourceInside : Bool
  terminal1Inside : Bool
  terminal2Inside : Bool
  terminal3Inside : Bool
  blocks :
    List (RunBlock (GroupedEntry p) (S2XExitMass p))
  trailing : S2XGap
  trailingNet : ℝ
  trailing_score_le_net : -trailing.adjusted p ≤ trailingNet
  group3_budget :
    ∀ block ∈ blocks,
      GroupedRun.thirdMass block.entries ≤ 1
  separated :
    ∀ {before block after},
      blocks = before ++ block :: after →
      before ≠ [] →
      1 ≤ (S2XExitMass.aggregateGap block.gap).raw
  prefix_net_bound :
    ∀ {pref},
      ListPrefix pref blocks →
      sourceLevel p sourceInside +
          (pref.map S2XRetained.blockNet).sum ≤ p.C
  internal_net_bound :
    ∀ {segment},
      ListInfix segment blocks →
      segment ≠ [] →
      S2XRetained.internalNet segment ≤ p.C
  global_net_bound :
    sourceLevel p sourceInside +
        (blocks.map S2XRetained.blockNet).sum +
          trailingNet ≤
      terminalWeight p terminal1Inside terminal2Inside
        terminal3Inside
  suffix_net_bound :
    ∀ {suffix},
      ListSuffix suffix blocks →
      suffix ≠ [] →
      S2XRetained.internalNet suffix + trailingNet ≤
        terminalWeight p terminal1Inside terminal2Inside
          terminal3Inside
  violation :
    1 + terminalCount terminal1Inside terminal2Inside
        terminal3Inside ≤
      sourceBalance sourceInside +
          (blocks.map S2XRetained.blockRaw).sum -
        (trailing.raw : ℤ)

noncomputable def S2XBlockMassModel.toScoreModel
    {p : Parameters} (model : S2XBlockMassModel p) :
    S2XScoreModel p where
  sourceInside := model.sourceInside
  terminal1Inside := model.terminal1Inside
  terminal2Inside := model.terminal2Inside
  terminal3Inside := model.terminal3Inside
  steps := model.blocks.map S2XRetained.blockOrdered
  trailing := model.trailing
  separated := by
    intro before step after hsplit hbefore
    obtain ⟨before', block, after', hfull, hbeforeMap,
      hstep, _⟩ :=
      ListMapping.cons_split_preimage
        S2XRetained.blockOrdered hsplit
    have hbefore' : before' ≠ [] := by
      intro hzero
      simp [hzero] at hbeforeMap
      exact hbefore hbeforeMap
    rw [← hstep]
    simpa [S2XRetained.blockOrdered] using
      model.separated hfull hbefore'
  prefix_bound := by
    intro pref hpref
    obtain ⟨actual, hactualPrefix, hprefMap⟩ :=
      ListMapping.prefix_preimage
        S2XRetained.blockOrdered hpref
    have hbudget :
        ∀ block ∈ actual,
          GroupedRun.thirdMass block.entries ≤ 1 := by
      obtain ⟨tail, hfull⟩ := hactualPrefix
      intro block hblock
      apply model.group3_budget block
      rw [hfull]
      simp [hblock]
    rw [hprefMap]
    have hscore :=
      s2xBlockPrefixScore_le_net actual hbudget
    have hnet :=
      model.prefix_net_bound hactualPrefix
    linarith
  internal_bound := by
    intro segment hsegment hne
    obtain ⟨actual, hactualInfix, hsegmentMap⟩ :=
      ListMapping.infix_preimage
        S2XRetained.blockOrdered hsegment
    have hactualNe : actual ≠ [] := by
      intro hzero
      simp [hzero] at hsegmentMap
      exact hne hsegmentMap
    have hbudget :
        ∀ block ∈ actual,
          GroupedRun.thirdMass block.entries ≤ 1 := by
      obtain ⟨left, right, hfull⟩ := hactualInfix
      intro block hblock
      apply model.group3_budget block
      rw [hfull]
      simp [hblock]
    rw [hsegmentMap]
    exact (s2xBlockInternalScore_le_net actual hbudget).trans
      (model.internal_net_bound hactualInfix hactualNe)
  global_bound := by
    have hscore :=
      s2xBlockPrefixScore_le_net
        model.blocks model.group3_budget
    linarith [model.trailing_score_le_net,
      model.global_net_bound]
  suffix_bound := by
    intro suffix hsuffix hne
    obtain ⟨actual, hactualSuffix, hsuffixMap⟩ :=
      ListMapping.suffix_preimage
        S2XRetained.blockOrdered hsuffix
    have hactualNe : actual ≠ [] := by
      intro hzero
      simp [hzero] at hsuffixMap
      exact hne hsuffixMap
    have hbudget :
        ∀ block ∈ actual,
          GroupedRun.thirdMass block.entries ≤ 1 := by
      obtain ⟨left, hfull⟩ := hactualSuffix
      intro block hblock
      apply model.group3_budget block
      rw [hfull]
      simp [hblock]
    rw [hsuffixMap]
    have hscore :=
      s2xBlockInternalScore_le_net actual hbudget
    linarith [model.trailing_score_le_net,
      model.suffix_net_bound hactualSuffix hactualNe]
  violation := by
    rw [s2xBlockRaw_map]
    exact model.violation

theorem S2XBlockMassModel.infeasible
    {p : Parameters} (model : S2XBlockMassModel p) :
    False :=
  model.toScoreModel.infeasible

end Msverify.K3.Q1

/-
# S2XCorrespondence.lean — graph witnesses imply the all-length model

This is the lossless correspondence for S2X-q1.  It starts from a literal
strict Hoffman cut witness, orders every crossing arc by the common PRE
position, deletes only zero-target entries, compresses maximal entry
runs, and constructs the block mass model.
-/
import Msverify.K3.Q1.BlockFrameSemantics

namespace Msverify

open K3Instance K3FractionalFlow

variable {V A : Type*} [Fintype V] [Fintype A]
variable [DecidableEq V] [DecidableEq A]
variable {tail head : A → V}
variable {I : K3Instance tail head}

namespace K3.Q1

theorem s2x_block_group3_budget
    (X : K3FractionalFlow tail head I)
    (hdec : ∀ i,
      PathDecomposition tail head I.source (I.terminal i)
        (I.demand i) (X.commodity i))
    (hm : I.m = 1) (hq : I.q = 1)
    (hopen : I.OpenRegime)
    (W : S2XCutWitness X)
    {position : A → ℕ}
    (hpre :
      ∀ i S τ,
        OrderedPrefixCrossingAt tail head
          I.source (I.demand i) (X.commodity i)
          position S τ)
    (order : OrderedCut
      (tail := tail) (head := head) position W.set)
    (block : RunBlock
      (GroupedEntry (I.q1Parameters hm hq hopen))
      (S2XExitMass (I.q1Parameters hm hq hopen)))
    (hmem :
      block ∈
        (compress
          (s2xRetention X hdec hm hq hopen W order).retained).blocks) :
    GroupedRun.thirdMass block.entries ≤ 1 := by
  let retention :=
    s2xRetention X hdec hm hq hopen W order
  let compression := compress retention.retained
  have hmem' : block ∈ compression.blocks := by
    simpa [compression, retention] using hmem
  rw [List.mem_iff_append] at hmem'
  obtain ⟨before, after, hsplit⟩ := hmem'
  have hword :
      retention.retained =
        before.flatMap RunBlock.expand ++
          block.gap.map RunAtom.exit ++
          block.entries.map RunAtom.entry ++
          (after.flatMap RunBlock.expand ++
            compression.trailing.map RunAtom.exit) := by
    calc
      retention.retained = compression.expand := by
        simpa [compression] using
          (compress_expand retention.retained).symm
      _ = _ := expand_block_split compression hsplit
  have hposition :
      (before.flatMap RunBlock.expand = [] ∧
          block.gap = []) ∨
        block.gap ≠ [] := by
    by_cases hgap : block.gap = []
    · left
      refine ⟨?_, hgap⟩
      have hbefore : before = [] := by
        by_contra hbefore
        have hnonempty :=
          separated_of_split
            (compress_separated retention.retained)
            hsplit hbefore
        exact hnonempty hgap
      simp [hbefore]
    · exact Or.inr hgap
  have hbound :=
    retention.retained_entry_run_le
      (s := I.source) (value := 1)
      (flow := X.q1Mass3)
      (by norm_num)
      (fun τ =>
        q1Mass3_prefix_crossing X hm hpre W.set τ)
      S2XRetained.atomThird
      (by
        intro a atom hselect
        exact s2xSelect_atomThird
          X hdec hm hq hopen W hselect)
      (by
        intro a ha hselect
        exact s2xSelect_none_third_nonneg
          X hdec hm hq hopen W order ha hselect)
      hword block.entries_ne_nil hposition
  simpa [S2XRetained.atomThird,
    GroupedRun.thirdMass, List.map_map,
    Function.comp_def] using hbound

theorem s2x_blocks_prefix_net_bound
    (X : K3FractionalFlow tail head I)
    (hdec : ∀ i,
      PathDecomposition tail head I.source (I.terminal i)
        (I.demand i) (X.commodity i))
    (hm : I.m = 1) (hq : I.q = 1)
    (hopen : I.OpenRegime)
    (W : S2XCutWitness X)
    {position : A → ℕ}
    (hpre :
      ∀ i S τ,
        OrderedPrefixCrossingAt tail head
          I.source (I.demand i) (X.commodity i)
          position S τ)
    (order : OrderedCut
      (tail := tail) (head := head) position W.set)
    {front : List
      (RunBlock
        (GroupedEntry (I.q1Parameters hm hq hopen))
        (S2XExitMass (I.q1Parameters hm hq hopen)))}
    (hfront :
      ListPrefix front
        (compress
          (s2xRetention
            X hdec hm hq hopen W order).retained).blocks) :
    sourceLevel (I.q1Parameters hm hq hopen)
          (decide (I.source ∈ W.set)) +
        (front.map S2XRetained.blockNet).sum ≤
      (I.q1Parameters hm hq hopen).C := by
  let p := I.q1Parameters hm hq hopen
  let retention :=
    s2xRetention X hdec hm hq hopen W order
  let compression := compress retention.retained
  have hfront' :
      ListPrefix front compression.blocks := by
    simpa [compression, retention] using hfront
  by_cases hne : front = []
  · subst front
    have hC : 0 ≤ p.C := by
      unfold Parameters.C
      linarith [p.alpha_pos, p.beta_pos]
    by_cases hs : I.source ∈ W.set
    · simp [p, sourceLevel, hs]
    · simpa [p, sourceLevel, hs] using hC
  · let lastBlock := front.getLast hne
    let priorBlocks := front.dropLast
    have hfrontLast :
        front = priorBlocks ++ [lastBlock] := by
      exact (List.dropLast_append_getLast hne).symm
    obtain ⟨remaining, hblocks⟩ := hfront'
    have hwordPrefix :
        retention.retained =
          front.flatMap RunBlock.expand ++
            (remaining.flatMap RunBlock.expand ++
              compression.trailing.map RunAtom.exit) := by
      calc
        retention.retained = compression.expand := by
          simpa [compression] using
            (compress_expand retention.retained).symm
        _ = _ := expand_blocks_prefix compression hblocks
    let lastEntry :=
      lastBlock.entries.getLast lastBlock.entries_ne_nil
    have hentriesDecomp :
        lastBlock.entries =
          lastBlock.entries.dropLast ++ [lastEntry] :=
      (List.dropLast_append_getLast
        lastBlock.entries_ne_nil).symm
    have hretainedSplit :
        retention.retained =
          ((priorBlocks.flatMap RunBlock.expand ++
              lastBlock.gap.map RunAtom.exit ++
              lastBlock.entries.dropLast.map RunAtom.entry) ++
            [RunAtom.entry lastEntry]) ++
          (remaining.flatMap RunBlock.expand ++
            compression.trailing.map RunAtom.exit) := by
      rw [hfrontLast] at hwordPrefix
      simp only [List.flatMap_append,
        List.flatMap_singleton, RunBlock.expand] at hwordPrefix
      rw [hentriesDecomp] at hwordPrefix
      simpa [List.map_append, List.append_assoc] using hwordPrefix
    have hbound :=
      retention.retained_prefix_ending_entry_le_exact
        (s := I.source)
        (value := p.C)
        (flow := X.q1TotalMass)
        (fun τ =>
          q1TotalMass_prefix_crossing
            X hm hq hopen hpre W.set τ)
        S2XRetained.atomNet
        (by
          intro a atom hselect
          exact s2xSelect_atomNet
            X hdec hm hq hopen W hselect)
        (by
          intro a ha hselect
          exact s2xSelect_none_total_nonneg
            X hdec hm hq hopen W order ha hselect)
        hretainedSplit
    have hprefixNet :
        ((front.flatMap RunBlock.expand).map
          S2XRetained.atomNet).sum =
          (front.map S2XRetained.blockNet).sum := by
      exact S2XRetained.net_expand_blocks front
    have hselectedPrefix :
        front.flatMap RunBlock.expand =
          (priorBlocks.flatMap RunBlock.expand ++
              lastBlock.gap.map RunAtom.exit ++
              lastBlock.entries.dropLast.map RunAtom.entry) ++
            [RunAtom.entry lastEntry] := by
      rw [hfrontLast]
      simp only [List.flatMap_append,
        List.flatMap_singleton, RunBlock.expand]
      rw [hentriesDecomp]
      simp [List.map_append, List.append_assoc]
    have hbound' :
        (front.map S2XRetained.blockNet).sum ≤
          if I.source ∈ W.set then 0 else p.C := by
      rw [← hprefixNet]
      rw [hselectedPrefix]
      exact hbound
    by_cases hs : I.source ∈ W.set
    · simp [sourceLevel, hs] at hbound' ⊢
      exact hbound'
    · simp [sourceLevel, hs] at hbound' ⊢
      exact hbound'

theorem s2x_blocks_internal_net_bound
    (X : K3FractionalFlow tail head I)
    (hdec : ∀ i,
      PathDecomposition tail head I.source (I.terminal i)
        (I.demand i) (X.commodity i))
    (hm : I.m = 1) (hq : I.q = 1)
    (hopen : I.OpenRegime)
    (W : S2XCutWitness X)
    {position : A → ℕ}
    (hpre :
      ∀ i S τ,
        OrderedPrefixCrossingAt tail head
          I.source (I.demand i) (X.commodity i)
          position S τ)
    (order : OrderedCut
      (tail := tail) (head := head) position W.set)
    {segment : List
      (RunBlock
        (GroupedEntry (I.q1Parameters hm hq hopen))
        (S2XExitMass (I.q1Parameters hm hq hopen)))}
    (hsegment :
      ListInfix segment
        (compress
          (s2xRetention
            X hdec hm hq hopen W order).retained).blocks)
    (hne : segment ≠ []) :
    S2XRetained.internalNet segment ≤
      (I.q1Parameters hm hq hopen).C := by
  let p := I.q1Parameters hm hq hopen
  let retention :=
    s2xRetention X hdec hm hq hopen W order
  let compression := compress retention.retained
  have hsegment' :
      ListInfix segment compression.blocks := by
    simpa [compression, retention] using hsegment
  cases hseg : segment with
  | nil => exact (hne hseg).elim
  | cons first rest =>
      obtain ⟨left, right, hblocks⟩ := hsegment'
      have hblocks' :
          compression.blocks =
            left ++ first :: (rest ++ right) := by
        rw [hseg] at hblocks
        simpa [List.append_assoc] using hblocks
      have hword :
          retention.retained =
            left.flatMap RunBlock.expand ++
              first.gap.map RunAtom.exit ++
              (first.entries.map RunAtom.entry ++
                rest.flatMap RunBlock.expand) ++
              (right.flatMap RunBlock.expand ++
                compression.trailing.map RunAtom.exit) := by
        have hsplit :=
          expand_block_split compression hblocks'
        calc
          retention.retained = compression.expand := by
            simpa [compression] using
              (compress_expand retention.retained).symm
          _ = _ := by
            simpa [List.flatMap_append,
              List.append_assoc] using hsplit
      obtain ⟨framePrior, lastEntry, hframe⟩ :=
        entry_frame_ends_entry first rest
      have hword' :
          retention.retained =
            left.flatMap RunBlock.expand ++
              first.gap.map RunAtom.exit ++
              (framePrior ++ [RunAtom.entry lastEntry]) ++
              (right.flatMap RunBlock.expand ++
                compression.trailing.map RunAtom.exit) := by
        rw [hframe] at hword
        exact hword
      have hposition :
          (left.flatMap RunBlock.expand = [] ∧
              first.gap = []) ∨
            first.gap ≠ [] := by
        by_cases hgap : first.gap = []
        · left
          refine ⟨?_, hgap⟩
          have hleft : left = [] := by
            by_contra hleft
            have hnonempty :=
              separated_of_split
                (compress_separated retention.retained)
                hblocks' hleft
            exact hnonempty hgap
          simp [hleft]
        · exact Or.inr hgap
      have hbound :=
        retention.retained_frame_ending_entry_le
          (s := I.source) (value := p.C)
          (flow := X.q1TotalMass)
          (by
            unfold Parameters.C
            linarith [p.alpha_pos, p.beta_pos])
          (fun τ =>
            q1TotalMass_prefix_crossing
              X hm hq hopen hpre W.set τ)
          S2XRetained.atomNet
          (by
            intro a atom hselect
            exact s2xSelect_atomNet
              X hdec hm hq hopen W hselect)
          (by
            intro a ha hselect
            exact s2xSelect_none_total_nonneg
              X hdec hm hq hopen W order ha hselect)
          hword' hposition
      rw [← hframe] at hbound
      have hnet :=
        S2XRetained.net_internal_expand first rest
      unfold S2XRetained.net at hnet
      rw [hnet] at hbound
      simpa [hseg] using hbound

theorem s2x_blocks_global_net_bound
    (X : K3FractionalFlow tail head I)
    (hdec : ∀ i,
      PathDecomposition tail head I.source (I.terminal i)
        (I.demand i) (X.commodity i))
    (hm : I.m = 1) (hq : I.q = 1)
    (hopen : I.OpenRegime)
    (W : S2XCutWitness X)
    {position : A → ℕ}
    (order : OrderedCut
      (tail := tail) (head := head) position W.set) :
    sourceLevel (I.q1Parameters hm hq hopen)
          (decide (I.source ∈ W.set)) +
        ((compress
          (s2xRetention X hdec hm hq hopen W order).retained).blocks.map
            S2XRetained.blockNet).sum +
        S2XExitMass.aggregateNet
          (compress
            (s2xRetention X hdec hm hq hopen W order).retained).trailing ≤
      terminalWeight (I.q1Parameters hm hq hopen)
        (decide (I.terminal 0 ∈ W.set))
        (decide (I.terminal 1 ∈ W.set))
        (decide (I.terminal 2 ∈ W.set)) := by
  let p := I.q1Parameters hm hq hopen
  let retention :=
    s2xRetention X hdec hm hq hopen W order
  let compression := compress retention.retained
  let terminalMass :=
    terminalWeight p
      (decide (I.terminal 0 ∈ W.set))
      (decide (I.terminal 1 ∈ W.set))
      (decide (I.terminal 2 ∈ W.set))
  have hglobal :=
    q1TotalMass_signed_global
      X hm hq hopen W.set order
  have hretained :=
    retention.retained_global_le
      (globalMass :=
        terminalMass -
          sourceLevel p (decide (I.source ∈ W.set)))
      hglobal
      S2XRetained.atomNet
      (by
        intro a atom hselect
        exact s2xSelect_atomNet
          X hdec hm hq hopen W hselect)
      (by
        intro a ha hselect
        exact s2xSelect_none_total_nonneg
          X hdec hm hq hopen W order ha hselect)
  have hexpand :
      compression.expand = retention.retained :=
    compress_expand retention.retained
  rw [← hexpand] at hretained
  change S2XRetained.net p compression.expand ≤
    terminalMass -
      sourceLevel p (decide (I.source ∈ W.set)) at hretained
  rw [S2XRetained.net_expand_compression] at hretained
  change
    sourceLevel p (decide (I.source ∈ W.set)) +
        (compression.blocks.map S2XRetained.blockNet).sum +
        S2XExitMass.aggregateNet compression.trailing ≤
      terminalMass
  linarith

theorem s2x_blocks_suffix_net_bound
    (X : K3FractionalFlow tail head I)
    (hdec : ∀ i,
      PathDecomposition tail head I.source (I.terminal i)
        (I.demand i) (X.commodity i))
    (hm : I.m = 1) (hq : I.q = 1)
    (hopen : I.OpenRegime)
    (W : S2XCutWitness X)
    {position : A → ℕ}
    (hpre :
      ∀ i S τ,
        OrderedPrefixCrossingAt tail head
          I.source (I.demand i) (X.commodity i)
          position S τ)
    (order : OrderedCut
      (tail := tail) (head := head) position W.set)
    {suffix : List
      (RunBlock
        (GroupedEntry (I.q1Parameters hm hq hopen))
        (S2XExitMass (I.q1Parameters hm hq hopen)))}
    (hsuffix :
      ListSuffix suffix
        (compress
          (s2xRetention
            X hdec hm hq hopen W order).retained).blocks)
    (hne : suffix ≠ []) :
    S2XRetained.internalNet suffix +
        S2XExitMass.aggregateNet
          (compress
            (s2xRetention
              X hdec hm hq hopen W order).retained).trailing ≤
      terminalWeight (I.q1Parameters hm hq hopen)
        (decide (I.terminal 0 ∈ W.set))
        (decide (I.terminal 1 ∈ W.set))
        (decide (I.terminal 2 ∈ W.set)) := by
  let p := I.q1Parameters hm hq hopen
  let retention :=
    s2xRetention X hdec hm hq hopen W order
  let compression := compress retention.retained
  let terminalMass :=
    terminalWeight p
      (decide (I.terminal 0 ∈ W.set))
      (decide (I.terminal 1 ∈ W.set))
      (decide (I.terminal 2 ∈ W.set))
  have hsuffix' :
      ListSuffix suffix compression.blocks := by
    simpa [compression, retention] using hsuffix
  cases hsuf : suffix with
  | nil => exact (hne hsuf).elim
  | cons first rest =>
      obtain ⟨left, hblocks⟩ := hsuffix'
      have hblocks' :
          compression.blocks = left ++ first :: rest := by
        rw [hsuf] at hblocks
        exact hblocks
      by_cases hgap : first.gap = []
      · have hleft : left = [] := by
          by_contra hleft
          have hnonempty :=
            separated_of_split
              (compress_separated retention.retained)
              hblocks' hleft
          exact hnonempty hgap
        have hblocksAll :
            compression.blocks = first :: rest := by
          simpa [hleft] using hblocks'
        have hglobal :=
          s2x_blocks_global_net_bound
            X hdec hm hq hopen W order
        have hnet :
            (compression.blocks.map
                S2XRetained.blockNet).sum =
              S2XRetained.internalNet (first :: rest) := by
          rw [hblocksAll]
          simp [S2XRetained.blockNet,
            S2XRetained.internalNet,
            S2XExitMass.aggregateNet, hgap]
        have hsource :
            0 ≤ sourceLevel p
              (decide (I.source ∈ W.set)) := by
          by_cases hs : I.source ∈ W.set
          · simp [sourceLevel, hs, Parameters.C]
            linarith [p.alpha_pos, p.beta_pos]
          · simp [sourceLevel, hs]
        change
          S2XRetained.internalNet (first :: rest) +
              S2XExitMass.aggregateNet compression.trailing ≤
            terminalMass
        change
          sourceLevel p (decide (I.source ∈ W.set)) +
              (compression.blocks.map
                S2XRetained.blockNet).sum +
              S2XExitMass.aggregateNet compression.trailing ≤
            terminalMass at hglobal
        rw [hnet] at hglobal
        linarith
      · have hsplit :=
          expand_block_split compression hblocks'
        have hword :
            retention.retained =
              left.flatMap RunBlock.expand ++
                first.gap.map RunAtom.exit ++
                first.entries.map RunAtom.entry ++
                (rest.flatMap RunBlock.expand ++
                  compression.trailing.map RunAtom.exit) := by
          calc
            retention.retained = compression.expand := by
              simpa [compression] using
                (compress_expand retention.retained).symm
            _ = _ := hsplit
        let lastExit := first.gap.getLast hgap
        have hgapDecomp :
            first.gap =
              first.gap.dropLast ++ [lastExit] :=
          (List.dropLast_append_getLast hgap).symm
        let frame :=
          (first.entries.map RunAtom.entry ++
            rest.flatMap RunBlock.expand) ++
              compression.trailing.map RunAtom.exit
        have hword' :
            retention.retained =
              (left.flatMap RunBlock.expand ++
                first.gap.dropLast.map RunAtom.exit) ++
                RunAtom.exit lastExit :: frame := by
          rw [hgapDecomp] at hword
          simpa [frame, List.map_append,
            List.append_assoc] using hword
        have hglobal :=
          q1TotalMass_signed_global
            X hm hq hopen W.set order
        have hglobal' :
            OrderedCut.signedSum
                (tail := tail) (head := head)
                X.q1TotalMass W.set order.arcs =
              terminalMass -
                if I.source ∈ W.set then p.C else 0 := by
          by_cases hs : I.source ∈ W.set <;>
            simpa [terminalMass, p, sourceLevel, hs] using hglobal
        have hbound :=
          retention.retained_suffix_after_exit_le
            (s := I.source) (value := p.C)
            (terminalMass := terminalMass)
            (flow := X.q1TotalMass)
            (fun τ =>
              q1TotalMass_prefix_crossing
                X hm hq hopen hpre W.set τ)
            hglobal'
            S2XRetained.atomNet
            (by
              intro a atom hselect
              exact s2xSelect_atomNet
                X hdec hm hq hopen W hselect)
            (by
              intro a ha hselect
              exact s2xSelect_none_total_nonneg
                X hdec hm hq hopen W order ha hselect)
            hword'
        have hframeNet :
            S2XRetained.net p frame =
              S2XRetained.internalNet (first :: rest) +
                S2XExitMass.aggregateNet
                  compression.trailing := by
          unfold frame
          rw [S2XRetained.net_append,
            S2XRetained.net_internal_expand]
          simp [S2XRetained.net, S2XRetained.atomNet,
            S2XExitMass.aggregateNet, List.map_map,
            Function.comp_def]
        change S2XRetained.net p frame ≤ terminalMass at hbound
        rw [hframeNet] at hbound
        simpa [hsuf] using hbound

theorem s2x_retained_raw_eq_cut
    (X : K3FractionalFlow tail head I)
    (hdec : ∀ i,
      PathDecomposition tail head I.source (I.terminal i)
        (I.demand i) (X.commodity i))
    (hm : I.m = 1) (hq : I.q = 1)
    (hopen : I.OpenRegime)
    (W : S2XCutWitness X)
    {position : A → ℕ}
    (order : OrderedCut
      (tail := tail) (head := head) position W.set) :
    S2XRetained.raw (I.q1Parameters hm hq hopen)
        (s2xRetention X hdec hm hq hopen W order).retained =
      (∑ a ∈ inCut tail head W.set,
          X.undiscountedLower a) -
        ∑ a ∈ outCut tail head W.set,
          (s2xUpper X a).getD 0 := by
  let retention :=
    s2xRetention X hdec hm hq hopen W order
  have hselected :
      ∀ {a atom}, retention.select a = some atom →
        S2XRetained.atomRaw atom = s2xArcRaw X W a := by
    intro a atom hselect
    simpa [retention, s2xRetention] using
      s2xSelect_atomRaw
        X hdec hm hq hopen W hselect
  have homitted :
      ∀ {a}, a ∈ order.arcs →
        retention.select a = none →
        s2xArcRaw X W a = 0 := by
    intro a ha hselect
    simpa [retention, s2xRetention] using
      s2xSelect_none_raw_zero
        X hdec hm hq hopen W order ha hselect
  have hfilter :=
    retention.filterMap_sum_eq_int
      (s2xArcRaw X W) S2XRetained.atomRaw
      hselected homitted order.arcs (fun _ ha => ha)
  change
    S2XRetained.raw (I.q1Parameters hm hq hopen)
        retention.retained =
      _ at hfilter
  have horder :
      (order.arcs.map (s2xArcRaw X W)).sum =
        (∑ a ∈ inCut tail head W.set,
            X.undiscountedLower a) -
          ∑ a ∈ outCut tail head W.set,
            (s2xUpper X a).getD 0 := by
    classical
    rw [← List.sum_toFinset _ order.nodup,
      order.arcs_toFinset]
    rw [Finset.sum_union
      (OrderedCut.inCut_disjoint_outCut
        (tail := tail) (head := head) W.set)]
    have hin :
        (∑ a ∈ inCut tail head W.set,
            s2xArcRaw X W a) =
          ∑ a ∈ inCut tail head W.set,
            X.undiscountedLower a := by
      apply Finset.sum_congr rfl
      intro a ha
      simp [s2xArcRaw, ha]
    have hout :
        (∑ a ∈ outCut tail head W.set,
            s2xArcRaw X W a) =
          -(∑ a ∈ outCut tail head W.set,
            (s2xUpper X a).getD 0) := by
      calc
        (∑ a ∈ outCut tail head W.set,
            s2xArcRaw X W a) =
            ∑ a ∈ outCut tail head W.set,
              -((s2xUpper X a).getD 0) := by
                apply Finset.sum_congr rfl
                intro a ha
                have hnotin :
                    a ∉ inCut tail head W.set :=
                  Finset.disjoint_right.mp
                    (OrderedCut.inCut_disjoint_outCut
                      (tail := tail) (head := head) W.set) ha
                simp [s2xArcRaw, hnotin]
        _ = _ := by
          rw [← Finset.sum_neg_distrib]
    rw [hin, hout]
    ring
  simpa [retention] using hfilter.trans horder

theorem s2x_retained_violation
    (X : K3FractionalFlow tail head I)
    (hdec : ∀ i,
      PathDecomposition tail head I.source (I.terminal i)
        (I.demand i) (X.commodity i))
    (hm : I.m = 1) (hq : I.q = 1)
    (hopen : I.OpenRegime)
    (W : S2XCutWitness X)
    {position : A → ℕ}
    (order : OrderedCut
      (tail := tail) (head := head) position W.set) :
    1 +
        terminalCount
          (decide (I.terminal 0 ∈ W.set))
          (decide (I.terminal 1 ∈ W.set))
          (decide (I.terminal 2 ∈ W.set)) ≤
      sourceBalance (decide (I.source ∈ W.set)) +
        S2XRetained.raw (I.q1Parameters hm hq hopen)
          (s2xRetention X hdec hm hq hopen W order).retained := by
  rw [s2x_retained_raw_eq_cut
    X hdec hm hq hopen W order]
  have hviolation := W.violation
  rw [absorbedSupply_sum] at hviolation
  by_cases hs : I.source ∈ W.set <;>
    by_cases ht1 : I.terminal 0 ∈ W.set <;>
    by_cases ht2 : I.terminal 1 ∈ W.set <;>
    by_cases ht3 : I.terminal 2 ∈ W.set <;>
    simp [hs, ht1, ht2, ht3, terminalCount,
      sourceBalance, hq] at hviolation ⊢ <;>
    omega

/-- The literal graph witness, after lossless ordered-word compression,
supplies every field of the proof-independent all-length block model. -/
noncomputable def s2xBlockMassModelOfWitness
    (X : K3FractionalFlow tail head I)
    (hdec : ∀ i,
      PathDecomposition tail head I.source (I.terminal i)
        (I.demand i) (X.commodity i))
    (hm : I.m = 1) (hq : I.q = 1)
    (hopen : I.OpenRegime)
    (W : S2XCutWitness X)
    {position : A → ℕ}
    (hpre :
      ∀ i S τ,
        OrderedPrefixCrossingAt tail head
          I.source (I.demand i) (X.commodity i)
          position S τ)
    (order : OrderedCut
      (tail := tail) (head := head) position W.set) :
    S2XBlockMassModel (I.q1Parameters hm hq hopen) := by
  let p := I.q1Parameters hm hq hopen
  let retention :=
    s2xRetention X hdec hm hq hopen W order
  let compression := compress retention.retained
  exact {
    sourceInside := decide (I.source ∈ W.set)
    terminal1Inside := decide (I.terminal 0 ∈ W.set)
    terminal2Inside := decide (I.terminal 1 ∈ W.set)
    terminal3Inside := decide (I.terminal 2 ∈ W.set)
    blocks := compression.blocks
    trailing := S2XExitMass.aggregateGap compression.trailing
    trailingNet := S2XExitMass.aggregateNet compression.trailing
    trailing_score_le_net :=
      S2XExitMass.aggregate_score_le_net compression.trailing
    group3_budget := by
      intro block hblock
      exact s2x_block_group3_budget
        X hdec hm hq hopen W hpre order block
        (by simpa [compression, retention] using hblock)
    separated := by
      intro before block after hsplit hbefore
      have hgap :
          block.gap ≠ [] :=
        separated_of_split
          (compress_separated retention.retained)
          (by simpa [compression] using hsplit)
          hbefore
      have hpositive :=
        S2XExitMass.aggregate_raw_pos hgap
      omega
    prefix_net_bound := by
      intro pref hpref
      exact s2x_blocks_prefix_net_bound
        X hdec hm hq hopen W hpre order
        (by simpa [compression, retention] using hpref)
    internal_net_bound := by
      intro segment hsegment hne
      exact s2x_blocks_internal_net_bound
        X hdec hm hq hopen W hpre order
        (by simpa [compression, retention] using hsegment)
        hne
    global_net_bound := by
      exact s2x_blocks_global_net_bound
        X hdec hm hq hopen W order
    suffix_net_bound := by
      intro suffix hsuffix hne
      exact s2x_blocks_suffix_net_bound
        X hdec hm hq hopen W hpre order
        (by simpa [compression, retention] using hsuffix)
        hne
    violation := by
      have hviolation :=
        s2x_retained_violation
          X hdec hm hq hopen W order
      have hexpand :
          compression.expand = retention.retained :=
        compress_expand retention.retained
      rw [← hexpand] at hviolation
      change
        1 +
              terminalCount
                (decide (I.terminal 0 ∈ W.set))
                (decide (I.terminal 1 ∈ W.set))
                (decide (I.terminal 2 ∈ W.set)) ≤
            sourceBalance (decide (I.source ∈ W.set)) +
              S2XRetained.raw p compression.expand at hviolation
      rw [S2XRetained.raw_expand_compression] at hviolation
      omega
  }

/-- No strict finite Hoffman obstruction to S2X-q1 exists.  This is the
literal graph-level all-length conclusion, not a finite-search result. -/
theorem S2XCutWitness.false
    (X : K3FractionalFlow tail head I)
    (hdec : ∀ i,
      PathDecomposition tail head I.source (I.terminal i)
        (I.demand i) (X.commodity i))
    (hm : I.m = 1) (hq : I.q = 1)
    (hopen : I.OpenRegime)
    (W : S2XCutWitness X)
    {position : A → ℕ}
    (hpre :
      ∀ i S τ,
        OrderedPrefixCrossingAt tail head
          I.source (I.demand i) (X.commodity i)
          position S τ)
    (order : OrderedCut
      (tail := tail) (head := head) position W.set) :
    False :=
  (s2xBlockMassModelOfWitness
    X hdec hm hq hopen W hpre order).infeasible

/-- Any arc with finite S2X upper capacity has a compatible hard lower
bound.  The non-thin finite class has load below `2c+ρ₂<3c`, so its
integer hard lower is at most two. -/
theorem s2xUpper_boundsValid
    (X : K3FractionalFlow tail head I)
    (hdec : ∀ i,
      PathDecomposition tail head I.source (I.terminal i)
        (I.demand i) (X.commodity i)) :
    ExtendedBoundsValid X.undiscountedLower (s2xUpper X) := by
  classical
  intro a
  refine ⟨X.undiscountedLower_nonneg a, ?_⟩
  intro u hu
  by_cases hthin : X.Thin a
  · have hzero :=
      (k3_window_certificate X hdec).thin_lower_zero a hthin
    simp [s2xUpper, hthin] at hu
    subst u
    omega
  · by_cases hwide : X.aggregate a < 2 * I.c + I.rho2
    · simp [s2xUpper, hthin, hwide] at hu
      subst u
      by_cases hzero : X.undiscountedLower a = 0
      · omega
      · have hlower :
            (X.undiscountedLower a : ℝ) <
              X.aggregate a / I.c :=
          (k3_window_certificate X hdec).lower_support
            a hzero |>.2.2.1
        have hratio : X.aggregate a / I.c < 3 := by
          apply (div_lt_iff₀ I.e2_pos).2
          have hload : X.aggregate a < 3 * I.c := by
            linarith [I.rho2_lt_c]
          simpa [K3Instance.c] using hload
        have hcast :
            (X.undiscountedLower a : ℝ) < 3 :=
          hlower.trans hratio
        have hint : X.undiscountedLower a < 3 := by
          exact_mod_cast hcast
        omega
    · simp [s2xUpper, hthin, hwide] at hu

/-- S2X-q1 satisfies every extended Hoffman cut inequality.  A failed
integer inequality would be exactly an `S2XCutWitness`; the all-length
ordered-word theorem rules that witness out. -/
theorem s2x_q1_cut
    (X : K3FractionalFlow tail head I)
    (hdec : ∀ i,
      PathDecomposition tail head I.source (I.terminal i)
        (I.demand i) (X.commodity i))
    (hm : I.m = 1) (hq : I.q = 1)
    (hopen : I.OpenRegime) :
    ExtendedHoffmanCutCondition tail head
      X.undiscountedLower (s2xUpper X)
      (absorbedSupply tail head I) := by
  classical
  obtain ⟨position, hinjective, _htopological, hpre⟩ :=
    K3FractionalFlow.prefix_crossing tail head X hdec
  intro S
  by_cases hinfinite :
      ∃ a ∈ outCut tail head S, s2xUpper X a = none
  · exact Or.inl hinfinite
  · right
    push Not at hinfinite
    by_contra hcut
    have hviolation :
        (∑ a ∈ outCut tail head S,
            (s2xUpper X a).getD 0) + 1 ≤
          (∑ v ∈ S, absorbedSupply tail head I v) +
            ∑ a ∈ inCut tail head S,
              X.undiscountedLower a := by
      omega
    let W : S2XCutWitness X := {
      set := S
      finite := by
        intro a ha
        exact hinfinite a ha
      violation := hviolation }
    let order : OrderedCut
        (tail := tail) (head := head) position W.set :=
      OrderedCut.canonical position hinjective W.set
    exact K3.Q1.S2XCutWitness.false
      X hdec hm hq hopen W hpre order

/-- A carrier satisfying the literal S2X-q1 optional upper profile. -/
structure S2XCappedCarrier
    (X : K3FractionalFlow tail head I) where
  carrier : A → ℤ
  bounds :
    ∀ a, X.undiscountedLower a ≤ carrier a ∧
      ∀ u, s2xUpper X a = some u → carrier a ≤ u
  divergence :
    ∀ v, div tail head carrier v = absorbedSupply tail head I v

/-- **Q1 / S2X-q1, graph-level all-length theorem.**  In the open
`m=q=1` regime the absorbed lower system admits an integral carrier with
capacity one on thin arcs, capacity two on every non-thin arc of load
below `2c+ρ₂`, and no upper cap above that threshold. -/
theorem s2x_q1
    (X : K3FractionalFlow tail head I)
    (hdec : ∀ i,
      PathDecomposition tail head I.source (I.terminal i)
        (I.demand i) (X.commodity i))
    (hm : I.m = 1) (hq : I.q = 1)
    (hopen : I.OpenRegime) :
    Nonempty (S2XCappedCarrier X) := by
  classical
  obtain ⟨n, hn⟩ :=
    extendedBoundedTransshipment_of_cut tail head
      (s2xUpper_boundsValid X hdec)
      (absorbedSupply_sum_zero
        (tail := tail) (head := head) (I := I))
      (s2x_q1_cut X hdec hm hq hopen)
  exact ⟨{
    carrier := n
    bounds := hn.1
    divergence := hn.2 }⟩

end K3.Q1

end Msverify

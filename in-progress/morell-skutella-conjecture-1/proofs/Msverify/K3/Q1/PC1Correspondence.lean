/-
# PC1Correspondence.lean — graph witnesses imply the all-length PC1 model

This is the lossless residual PC1(d) correspondence.  A literal strict
Hoffman witness is put in the common topological arc order, zero-target
entries alone are deleted, maximal positive-entry runs are compressed,
and every ordinary and group-3-thread frame is derived from PRE and
conservation.
-/
import Msverify.K3.Q1.PC1BlockSemantics

namespace Msverify

open K3Instance K3FractionalFlow

variable {V A : Type*} [Fintype V] [Fintype A]
variable [DecidableEq V] [DecidableEq A]
variable {tail head : A → V}
variable {I : K3Instance tail head}

namespace K3.Q1

theorem pc1_block_group3_budget
    (X : K3FractionalFlow tail head I)
    (hdec : ∀ i,
      PathDecomposition tail head I.source (I.terminal i)
        (I.demand i) (X.commodity i))
    (hm : I.m = 1) (hq : I.q = 1)
    (hopen : I.OpenRegime)
    (capArc : A) (W : PC1CutWitness X capArc)
    {position : A → ℕ}
    (hpre :
      ∀ i S τ,
        OrderedPrefixCrossingAt tail head
          I.source (I.demand i) (X.commodity i)
          position S τ)
    (order : OrderedCut
      (tail := tail) (head := head) position W.set)
    (block : RunBlock
      (GroupedEntry (I.q1Parameters hm hq hopen)) A)
    (hmem :
      block ∈
        (compress
          (pc1Retention X hdec hm hq hopen
            capArc W order).retained).blocks) :
    GroupedRun.thirdMass block.entries ≤ 1 := by
  let retention :=
    pc1Retention X hdec hm hq hopen capArc W order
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
      (PC1GraphWord.atomThird X)
      (by
        intro a atom hselect
        exact pc1Select_atomThird
          X hdec hm hq hopen capArc W hselect)
      (by
        intro a ha hselect
        exact pc1Select_none_third_nonneg
          X hdec hm hq hopen capArc W order ha hselect)
      hword block.entries_ne_nil hposition
  simpa [PC1GraphWord.atomThird,
    GroupedRun.thirdMass, List.map_map,
    Function.comp_def] using hbound

theorem pc1_blocks_internal_net_bound
    (X : K3FractionalFlow tail head I)
    (hdec : ∀ i,
      PathDecomposition tail head I.source (I.terminal i)
        (I.demand i) (X.commodity i))
    (hm : I.m = 1) (hq : I.q = 1)
    (hopen : I.OpenRegime)
    (capArc : A) (W : PC1CutWitness X capArc)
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
        (GroupedEntry (I.q1Parameters hm hq hopen)) A)}
    (hsegment :
      ListInfix segment
        (compress
          (pc1Retention X hdec hm hq hopen
            capArc W order).retained).blocks)
    (hne : segment ≠ []) :
    PC1GraphBlock.internalNet X segment ≤
      (I.q1Parameters hm hq hopen).C := by
  let p := I.q1Parameters hm hq hopen
  let retention :=
    pc1Retention X hdec hm hq hopen capArc W order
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
          (PC1GraphWord.atomNet X)
          (by
            intro a atom hselect
            exact pc1Select_atomNet
              X hdec hm hq hopen capArc W hselect)
          (by
            intro a ha hselect
            exact pc1Select_none_total_nonneg
              X hdec hm hq hopen capArc W order ha hselect)
          hword' hposition
      rw [← hframe] at hbound
      have hnet :=
        PC1GraphBlock.net_internal_expand X first rest
      unfold PC1GraphWord.net at hnet
      rw [hnet] at hbound
      simpa [hseg] using hbound

theorem pc1_blocks_global_net_bound
    (X : K3FractionalFlow tail head I)
    (hdec : ∀ i,
      PathDecomposition tail head I.source (I.terminal i)
        (I.demand i) (X.commodity i))
    (hm : I.m = 1) (hq : I.q = 1)
    (hopen : I.OpenRegime)
    (capArc : A) (W : PC1CutWitness X capArc)
    (hs : I.source ∉ W.set)
    {position : A → ℕ}
    (order : OrderedCut
      (tail := tail) (head := head) position W.set) :
    let compression :=
      compress
        (pc1Retention X hdec hm hq hopen
          capArc W order).retained
    (compression.blocks.map
        (PC1GraphBlock.blockNet X)).sum +
      PC1GraphBlock.gapNet X compression.trailing ≤
        terminalWeight (I.q1Parameters hm hq hopen)
          (decide (I.terminal 0 ∈ W.set))
          (decide (I.terminal 1 ∈ W.set))
          (decide (I.terminal 2 ∈ W.set)) := by
  let p := I.q1Parameters hm hq hopen
  let retention :=
    pc1Retention X hdec hm hq hopen capArc W order
  let compression := compress retention.retained
  let terminalMass :=
    terminalWeight p
      (decide (I.terminal 0 ∈ W.set))
      (decide (I.terminal 1 ∈ W.set))
      (decide (I.terminal 2 ∈ W.set))
  have hglobal :=
    q1TotalMass_signed_global
      X hm hq hopen W.set order
  have hglobal' :
      OrderedCut.signedSum
          (tail := tail) (head := head)
          X.q1TotalMass W.set order.arcs =
        terminalMass := by
    simpa [terminalMass, p, sourceLevel, hs] using hglobal
  have hretained :=
    retention.retained_global_le
      (globalMass := terminalMass)
      hglobal'
      (PC1GraphWord.atomNet X)
      (by
        intro a atom hselect
        exact pc1Select_atomNet
          X hdec hm hq hopen capArc W hselect)
      (by
        intro a ha hselect
        exact pc1Select_none_total_nonneg
          X hdec hm hq hopen capArc W order ha hselect)
  have hexpand :
      compression.expand = retention.retained :=
    compress_expand retention.retained
  rw [← hexpand] at hretained
  change PC1GraphWord.net X compression.expand ≤
    terminalMass at hretained
  rw [PC1GraphBlock.net_expand_compression] at hretained
  exact hretained

theorem pc1_blocks_suffix_net_bound
    (X : K3FractionalFlow tail head I)
    (hdec : ∀ i,
      PathDecomposition tail head I.source (I.terminal i)
        (I.demand i) (X.commodity i))
    (hm : I.m = 1) (hq : I.q = 1)
    (hopen : I.OpenRegime)
    (capArc : A) (W : PC1CutWitness X capArc)
    (hs : I.source ∉ W.set)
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
        (GroupedEntry (I.q1Parameters hm hq hopen)) A)}
    (hsuffix :
      ListSuffix suffix
        (compress
          (pc1Retention X hdec hm hq hopen
            capArc W order).retained).blocks)
    (hne : suffix ≠ []) :
    PC1GraphBlock.internalNet X suffix +
        PC1GraphBlock.gapNet X
          (compress
            (pc1Retention X hdec hm hq hopen
              capArc W order).retained).trailing ≤
      terminalWeight (I.q1Parameters hm hq hopen)
        (decide (I.terminal 0 ∈ W.set))
        (decide (I.terminal 1 ∈ W.set))
        (decide (I.terminal 2 ∈ W.set)) := by
  let p := I.q1Parameters hm hq hopen
  let retention :=
    pc1Retention X hdec hm hq hopen capArc W order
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
          pc1_blocks_global_net_bound
            X hdec hm hq hopen capArc W hs order
        have hnet :
            (compression.blocks.map
                (PC1GraphBlock.blockNet X)).sum =
              PC1GraphBlock.internalNet X (first :: rest) := by
          rw [hblocksAll]
          simp [PC1GraphBlock.blockNet,
            PC1GraphBlock.internalNet,
            PC1GraphBlock.gapNet, hgap]
        change
          PC1GraphBlock.internalNet X (first :: rest) +
              PC1GraphBlock.gapNet X compression.trailing ≤
            terminalMass
        change
          (compression.blocks.map
              (PC1GraphBlock.blockNet X)).sum +
              PC1GraphBlock.gapNet X compression.trailing ≤
            terminalMass at hglobal
        rwa [hnet] at hglobal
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
            (PC1GraphWord.atomNet X)
            (by
              intro a atom hselect
              exact pc1Select_atomNet
                X hdec hm hq hopen capArc W hselect)
            (by
              intro a ha hselect
              exact pc1Select_none_total_nonneg
                X hdec hm hq hopen capArc W order ha hselect)
            hword'
        have hframeNet :
            PC1GraphWord.net X frame =
              PC1GraphBlock.internalNet X (first :: rest) +
                PC1GraphBlock.gapNet X
                  compression.trailing := by
          unfold frame
          rw [PC1GraphWord.net_append,
            PC1GraphBlock.net_internal_expand]
          simp [PC1GraphWord.net, PC1GraphWord.atomNet,
            PC1GraphBlock.gapNet, List.map_map,
            Function.comp_def]
          exact PC1GraphBlock.sum_map_neg_real
            X.q1TotalMass compression.trailing
        change PC1GraphWord.net X frame ≤ terminalMass at hbound
        rw [hframeNet] at hbound
        simpa [hsuf] using hbound

theorem pc1_blocks_suffix_third_bound
    (X : K3FractionalFlow tail head I)
    (hdec : ∀ i,
      PathDecomposition tail head I.source (I.terminal i)
        (I.demand i) (X.commodity i))
    (hm : I.m = 1) (hq : I.q = 1)
    (hopen : I.OpenRegime)
    (capArc : A) (W : PC1CutWitness X capArc)
    (hs : I.source ∉ W.set)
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
        (GroupedEntry (I.q1Parameters hm hq hopen)) A)}
    (hsuffix :
      ListSuffix suffix
        (compress
          (pc1Retention X hdec hm hq hopen
            capArc W order).retained).blocks)
    (hne : suffix ≠ []) :
    PC1GraphBlock.internalThirdNet X suffix +
        PC1GraphBlock.gapThirdNet X
          (compress
            (pc1Retention X hdec hm hq hopen
              capArc W order).retained).trailing ≤
      if I.terminal 2 ∈ W.set then 1 else 0 := by
  let retention :=
    pc1Retention X hdec hm hq hopen capArc W order
  let compression := compress retention.retained
  let terminalMass : ℝ :=
    if I.terminal 2 ∈ W.set then 1 else 0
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
          q1Mass3_signed_global X hm W.set order
        have hglobal' :
            OrderedCut.signedSum
                (tail := tail) (head := head)
                X.q1Mass3 W.set order.arcs =
              terminalMass := by
          simpa [terminalMass, hs] using hglobal
        have hretained :=
          retention.retained_global_le
            (globalMass := terminalMass)
            hglobal'
            (PC1GraphWord.atomThird X)
            (by
              intro a atom hselect
              exact pc1Select_atomThird
                X hdec hm hq hopen capArc W hselect)
            (by
              intro a ha hselect
              exact pc1Select_none_third_nonneg
                X hdec hm hq hopen capArc W order ha hselect)
        have hexpand :
            compression.expand = retention.retained :=
          compress_expand retention.retained
        rw [← hexpand] at hretained
        change
          PC1GraphWord.third X compression.expand ≤
            terminalMass at hretained
        rw [PC1GraphBlock.third_expand_compression] at hretained
        have hnet :
            (compression.blocks.map
                (PC1GraphBlock.blockThirdNet X)).sum =
              PC1GraphBlock.internalThirdNet
                X (first :: rest) := by
          rw [hblocksAll]
          simp [PC1GraphBlock.blockThirdNet,
            PC1GraphBlock.internalThirdNet,
            PC1GraphBlock.gapThirdNet, hgap]
        rw [hnet] at hretained
        simpa [terminalMass, hsuf] using hretained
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
          q1Mass3_signed_global X hm W.set order
        have hglobal' :
            OrderedCut.signedSum
                (tail := tail) (head := head)
                X.q1Mass3 W.set order.arcs =
              terminalMass -
                if I.source ∈ W.set then 1 else 0 := by
          simpa [terminalMass] using hglobal
        have hbound :=
          retention.retained_suffix_after_exit_le
            (s := I.source) (value := 1)
            (terminalMass := terminalMass)
            (flow := X.q1Mass3)
            (fun τ =>
              q1Mass3_prefix_crossing
                X hm hpre W.set τ)
            hglobal'
            (PC1GraphWord.atomThird X)
            (by
              intro a atom hselect
              exact pc1Select_atomThird
                X hdec hm hq hopen capArc W hselect)
            (by
              intro a ha hselect
              exact pc1Select_none_third_nonneg
                X hdec hm hq hopen capArc W order ha hselect)
            hword'
        have hframeNet :
            PC1GraphWord.third X frame =
              PC1GraphBlock.internalThirdNet
                  X (first :: rest) +
                PC1GraphBlock.gapThirdNet X
                  compression.trailing := by
          unfold frame
          rw [PC1GraphWord.third_append,
            PC1GraphBlock.third_internal_expand]
          simp [PC1GraphWord.third, PC1GraphWord.atomThird,
            PC1GraphBlock.gapThirdNet, List.map_map,
            Function.comp_def]
          exact PC1GraphBlock.sum_map_neg_real
            X.q1Mass3 compression.trailing
        change PC1GraphWord.third X frame ≤
          terminalMass at hbound
        rw [hframeNet] at hbound
        simpa [terminalMass, hsuf] using hbound

/-- The group-3 terminal thread starts at `openFirst`, not at the
beginning of the surrounding ordinary suffix.  Thus the blocks in
`before` must be discarded before applying the group-3 suffix bound.
This corollary records that direction explicitly. -/
theorem pc1_blocks_open_third_bound
    (X : K3FractionalFlow tail head I)
    (hdec : ∀ i,
      PathDecomposition tail head I.source (I.terminal i)
        (I.demand i) (X.commodity i))
    (hm : I.m = 1) (hq : I.q = 1)
    (hopen : I.OpenRegime)
    (capArc : A) (W : PC1CutWitness X capArc)
    (hs : I.source ∉ W.set)
    {position : A → ℕ}
    (hpre :
      ∀ i S τ,
        OrderedPrefixCrossingAt tail head
          I.source (I.demand i) (X.commodity i)
          position S τ)
    (order : OrderedCut
      (tail := tail) (head := head) position W.set)
    {before : List
      (RunBlock
        (GroupedEntry (I.q1Parameters hm hq hopen)) A)}
    {openFirst : RunBlock
      (GroupedEntry (I.q1Parameters hm hq hopen)) A}
    {after : List
      (RunBlock
        (GroupedEntry (I.q1Parameters hm hq hopen)) A)}
    (hsuffix :
      ListSuffix (before ++ openFirst :: after)
        (compress
          (pc1Retention X hdec hm hq hopen
            capArc W order).retained).blocks) :
    PC1GraphBlock.internalThirdNet X (openFirst :: after) +
        PC1GraphBlock.gapThirdNet X
          (compress
            (pc1Retention X hdec hm hq hopen
              capArc W order).retained).trailing ≤
      if I.terminal 2 ∈ W.set then 1 else 0 := by
  obtain ⟨left, hfull⟩ := hsuffix
  apply pc1_blocks_suffix_third_bound
    X hdec hm hq hopen capArc W hs hpre order
      (suffix := openFirst :: after)
  · refine ⟨left ++ before, ?_⟩
    simpa [List.append_assoc] using hfull
  · simp

theorem pc1_retained_raw_eq_cut
    (X : K3FractionalFlow tail head I)
    (hdec : ∀ i,
      PathDecomposition tail head I.source (I.terminal i)
        (I.demand i) (X.commodity i))
    (hm : I.m = 1) (hq : I.q = 1)
    (hopen : I.OpenRegime)
    (capArc : A) (W : PC1CutWitness X capArc)
    {position : A → ℕ}
    (order : OrderedCut
      (tail := tail) (head := head) position W.set) :
    PC1GraphWord.raw X capArc
        (pc1Retention X hdec hm hq hopen
          capArc W order).retained =
      (∑ a ∈ inCut tail head W.set,
          X.undiscountedLower a) -
        ∑ a ∈ outCut tail head W.set,
          (pc1Upper X capArc a).getD 0 := by
  let retention :=
    pc1Retention X hdec hm hq hopen capArc W order
  have hselected :
      ∀ {a atom}, retention.select a = some atom →
        PC1GraphWord.atomRaw X capArc atom =
          pc1ArcRaw X capArc W a := by
    intro a atom hselect
    simpa [retention, pc1Retention] using
      pc1Select_atomRaw
        X hdec hm hq hopen capArc W hselect
  have homitted :
      ∀ {a}, a ∈ order.arcs →
        retention.select a = none →
        pc1ArcRaw X capArc W a = 0 := by
    intro a ha hselect
    simpa [retention, pc1Retention] using
      pc1Select_none_raw_zero
        X hdec hm hq hopen capArc W order ha hselect
  have hfilter :=
    retention.filterMap_sum_eq_int
      (pc1ArcRaw X capArc W)
      (PC1GraphWord.atomRaw X capArc)
      hselected homitted order.arcs (fun _ ha => ha)
  change
    PC1GraphWord.raw X capArc retention.retained = _ at hfilter
  have horder :
      (order.arcs.map (pc1ArcRaw X capArc W)).sum =
        (∑ a ∈ inCut tail head W.set,
            X.undiscountedLower a) -
          ∑ a ∈ outCut tail head W.set,
            (pc1Upper X capArc a).getD 0 := by
    classical
    rw [← List.sum_toFinset _ order.nodup,
      order.arcs_toFinset]
    rw [Finset.sum_union
      (OrderedCut.inCut_disjoint_outCut
        (tail := tail) (head := head) W.set)]
    have hin :
        (∑ a ∈ inCut tail head W.set,
            pc1ArcRaw X capArc W a) =
          ∑ a ∈ inCut tail head W.set,
            X.undiscountedLower a := by
      apply Finset.sum_congr rfl
      intro a ha
      simp [pc1ArcRaw, ha]
    have hout :
        (∑ a ∈ outCut tail head W.set,
            pc1ArcRaw X capArc W a) =
          -(∑ a ∈ outCut tail head W.set,
            (pc1Upper X capArc a).getD 0) := by
      calc
        (∑ a ∈ outCut tail head W.set,
            pc1ArcRaw X capArc W a) =
            ∑ a ∈ outCut tail head W.set,
              -((pc1Upper X capArc a).getD 0) := by
                apply Finset.sum_congr rfl
                intro a ha
                have hnotin :
                    a ∉ inCut tail head W.set :=
                  Finset.disjoint_right.mp
                    (OrderedCut.inCut_disjoint_outCut
                      (tail := tail) (head := head) W.set) ha
                simp [pc1ArcRaw, hnotin]
        _ = _ := by
          rw [← Finset.sum_neg_distrib]
    rw [hin, hout]
    ring
  simpa [retention] using hfilter.trans horder

theorem pc1_retained_violation
    (X : K3FractionalFlow tail head I)
    (hdec : ∀ i,
      PathDecomposition tail head I.source (I.terminal i)
        (I.demand i) (X.commodity i))
    (hm : I.m = 1) (hq : I.q = 1)
    (hopen : I.OpenRegime)
    (capArc : A) (hcapMid : X.Mid capArc)
    (W : PC1CutWitness X capArc)
    {position : A → ℕ}
    (order : OrderedCut
      (tail := tail) (head := head) position W.set) :
    1 +
        terminalCount
          (decide (I.terminal 0 ∈ W.set))
          (decide (I.terminal 1 ∈ W.set))
          (decide (I.terminal 2 ∈ W.set)) ≤
      PC1GraphWord.raw X capArc
        (pc1Retention X hdec hm hq hopen
          capArc W order).retained := by
  rw [pc1_retained_raw_eq_cut
    X hdec hm hq hopen capArc W order]
  have hs :=
    W.source_not_mem X hdec hm capArc hcapMid
  have hviolation := W.violation
  rw [absorbedSupply_sum] at hviolation
  by_cases ht1 : I.terminal 0 ∈ W.set <;>
    by_cases ht2 : I.terminal 1 ∈ W.set <;>
    by_cases ht3 : I.terminal 2 ∈ W.set <;>
    simp [hs, ht1, ht2, ht3, terminalCount,
      hq] at hviolation ⊢ <;>
    omega

/-- A literal strict PC1 graph obstruction supplies every field of the
all-length grouped-mass model.  In particular, the unique-star fields
are consequences of the nodup ordered cut, not extra assumptions. -/
noncomputable def pc1MassModelOfWitness
    (X : K3FractionalFlow tail head I)
    (hdec : ∀ i,
      PathDecomposition tail head I.source (I.terminal i)
        (I.demand i) (X.commodity i))
    (hm : I.m = 1) (hq : I.q = 1)
    (hopen : I.OpenRegime)
    (capArc : A) (hcapMid : X.Mid capArc)
    (hcapThird : X.commodity 2 capArc = 0)
    (W : PC1CutWitness X capArc)
    {position : A → ℕ}
    (hpre :
      ∀ i S τ,
        OrderedPrefixCrossingAt tail head
          I.source (I.demand i) (X.commodity i)
          position S τ)
    (order : OrderedCut
      (tail := tail) (head := head) position W.set) :
    PC1MassModel (I.q1Parameters hm hq hopen) := by
  classical
  let p := I.q1Parameters hm hq hopen
  let retention :=
    pc1Retention X hdec hm hq hopen capArc W order
  let compression := compress retention.retained
  have hs :
      I.source ∉ W.set :=
    W.source_not_mem X hdec hm capArc hcapMid
  have hallNodup :
      (compression.blocks.flatMap RunBlock.gap ++
        compression.trailing).Nodup := by
    simpa [compression, retention] using
      pc1Compression_exits_nodup
        X hdec hm hq hopen capArc W order
  have hallOut :
      ∀ a ∈ compression.blocks.flatMap RunBlock.gap ++
          compression.trailing,
        a ∈ outCut tail head W.set := by
    simpa [compression, retention] using
      pc1Compression_exits_out
        X hdec hm hq hopen capArc W order
  have hbudget :
      ∀ block ∈ compression.blocks,
        GroupedRun.thirdMass block.entries ≤ 1 := by
    intro block hblock
    exact pc1_block_group3_budget
      X hdec hm hq hopen capArc W hpre order block
      (by simpa [compression, retention] using hblock)
  let step :=
    pc1MassStepFor X hdec hm hq hopen
      capArc hcapMid hcapThird W
      compression.blocks compression.trailing
      hallNodup hallOut hbudget
  have hstepGap :
      ∀ block ∈ compression.blocks,
        (step block).gap =
          pc1GraphGap X capArc block.gap := by
    intro block hblock
    simpa [step] using
      pc1MassStepFor_gap
        X hdec hm hq hopen capArc hcapMid hcapThird W
        compression.blocks compression.trailing
        hallNodup hallOut hbudget hblock
  have hstepEntries :
      ∀ block ∈ compression.blocks,
        (step block).entries = block.entries := by
    intro block hblock
    simpa [step] using
      pc1MassStepFor_entries
        X hdec hm hq hopen capArc hcapMid hcapThird W
        compression.blocks compression.trailing
        hallNodup hallOut hbudget hblock
  have hstepNet :
      ∀ block ∈ compression.blocks,
        (step block).net =
          PC1GraphBlock.blockNet X block := by
    intro block hblock
    simpa [step] using
      pc1MassStepFor_net
        X hdec hm hq hopen capArc hcapMid hcapThird W
        compression.blocks compression.trailing
        hallNodup hallOut hbudget hblock
  have hstepThird :
      ∀ block ∈ compression.blocks,
        (step block).thirdNet =
          PC1GraphBlock.blockThirdNet X block := by
    intro block hblock
    simpa [step] using
      pc1MassStepFor_thirdNet
        X hdec hm hq hopen capArc hcapMid hcapThird W
        compression.blocks compression.trailing
        hallNodup hallOut hbudget hblock
  exact {
    terminal1Inside := decide (I.terminal 0 ∈ W.set)
    terminal2Inside := decide (I.terminal 1 ∈ W.set)
    terminal3Inside := decide (I.terminal 2 ∈ W.set)
    steps := compression.blocks.map step
    trailing :=
      pc1GraphGap X capArc compression.trailing
    trailingNet :=
      PC1GraphBlock.gapNet X compression.trailing
    trailingThirdNet :=
      PC1GraphBlock.gapThirdNet X compression.trailing
    trailing_ordinary_le := by
      exact PC1GraphBlock.ordinary_gap_le
        X hm hq hopen capArc hcapMid W
        (PC1GraphBlock.trailing_nodup hallNodup)
        (PC1GraphBlock.trailing_out hallOut)
    trailing_open_le := by
      exact PC1GraphBlock.open_gap_le
        X hdec hm hq hopen capArc hcapMid hcapThird W
        (PC1GraphBlock.trailing_nodup hallNodup)
        (PC1GraphBlock.trailing_out hallOut)
    separated := by
      intro before actual after hsplit hbefore
      obtain ⟨before', block, after', hfull,
        hbeforeMap, hblockMap, _⟩ :=
        ListMapping.cons_split_preimage step hsplit
      have hbefore' : before' ≠ [] := by
        intro hzero
        simp [hzero] at hbeforeMap
        exact hbefore hbeforeMap
      have hgap :
          block.gap ≠ [] :=
        separated_of_split
          (compress_separated retention.retained)
          (by simpa [compression] using hfull)
          hbefore'
      have hblockMem :
          block ∈ compression.blocks := by
        rw [hfull]
        simp
      have hpositive :=
        PC1GraphBlock.gap_raw_pos
          X capArc hcapMid W hgap
          (PC1GraphBlock.gap_out
            hallOut hblockMem)
      rw [← hblockMap,
        hstepGap block hblockMem]
      omega
    unique_star := by
      intro before actual after hsplit
      obtain ⟨before', block, after', hfull,
        hbeforeMap, hblockMap, _⟩ :=
        ListMapping.cons_split_preimage step hsplit
      have hblockMem :
          block ∈ compression.blocks := by
        rw [hfull]
        simp
      have hbeforeMem :
          ∀ prior ∈ before',
            prior ∈ compression.blocks := by
        intro prior hprior
        rw [hfull]
        simp [hprior]
      have hstarBefore :
          pc1StarSeen
              ((before'.map step).map
                PC1MassStep.ordered) =
            decide
              (capArc ∈
                before'.flatMap RunBlock.gap) := by
        apply pc1StarSeen_map_eq capArc step before'
        intro prior hprior
        rw [hstepGap prior (hbeforeMem prior hprior)]
        simp
      by_cases hseen :
          capArc ∈ before'.flatMap RunBlock.gap
      · right
        have hallLayout :
            (before'.flatMap RunBlock.gap ++
              (block.gap ++
                after'.flatMap RunBlock.gap ++
                  compression.trailing)).Nodup := by
          rw [hfull] at hallNodup
          simpa [List.flatMap_append,
            List.append_assoc] using hallNodup
        have hdisjoint :=
          hallLayout.disjoint
        have hnotBlock : capArc ∉ block.gap := by
          intro hcurrent
          exact (List.disjoint_left.mp hdisjoint)
            hseen (by simp [hcurrent])
        rw [← hblockMap,
          hstepGap block hblockMem]
        simp [hnotBlock]
      · left
        rw [hbeforeMap, hstarBefore]
        simp [hseen]
    trailing_unique := by
      have hstarBlocks :
          pc1StarSeen
              ((compression.blocks.map step).map
                PC1MassStep.ordered) =
            decide
              (capArc ∈
                compression.blocks.flatMap
                  RunBlock.gap) := by
        apply pc1StarSeen_map_eq
          capArc step compression.blocks
        intro block hblock
        rw [hstepGap block hblock]
        simp
      by_cases hseen :
          capArc ∈
            compression.blocks.flatMap RunBlock.gap
      · right
        have hdisjoint := hallNodup.disjoint
        have hnotTrailing :
            capArc ∉ compression.trailing := by
          intro htrailing
          exact (List.disjoint_left.mp hdisjoint)
            hseen htrailing
        simp [hnotTrailing]
      · left
        rw [hstarBlocks]
        simp [hseen]
    ordinary_net_bound := by
      intro segment hsegment hne
      obtain ⟨actual, hactualInfix, hsegmentMap⟩ :=
        ListMapping.infix_preimage step hsegment
      have hactualMem :
          ∀ block ∈ actual,
            block ∈ compression.blocks := by
        obtain ⟨left, right, hfull⟩ := hactualInfix
        intro block hblock
        rw [hfull]
        simp [hblock]
      have hactualNe : actual ≠ [] := by
        intro hzero
        simp [hzero] at hsegmentMap
        exact hne hsegmentMap
      rw [hsegmentMap,
        pc1MassOrdinaryInternal_map_eq
          X step actual
          (fun block hblock =>
            hstepEntries block
              (hactualMem block hblock))
          (fun block hblock =>
            hstepNet block
              (hactualMem block hblock))]
      exact pc1_blocks_internal_net_bound
        X hdec hm hq hopen capArc W hpre order
        (by simpa [compression, retention] using hactualInfix)
        hactualNe
    ordinary_terminal_net_bound := by
      intro suffix hsuffix hne
      obtain ⟨actual, hactualSuffix, hsuffixMap⟩ :=
        ListMapping.suffix_preimage step hsuffix
      have hactualMem :
          ∀ block ∈ actual,
            block ∈ compression.blocks := by
        obtain ⟨left, hfull⟩ := hactualSuffix
        intro block hblock
        rw [hfull]
        simp [hblock]
      have hactualNe : actual ≠ [] := by
        intro hzero
        simp [hzero] at hsuffixMap
        exact hne hsuffixMap
      rw [hsuffixMap,
        pc1MassOrdinaryInternal_map_eq
          X step actual
          (fun block hblock =>
            hstepEntries block
              (hactualMem block hblock))
          (fun block hblock =>
            hstepNet block
              (hactualMem block hblock))]
      exact pc1_blocks_suffix_net_bound
        X hdec hm hq hopen capArc W hs hpre order
        (by simpa [compression, retention] using hactualSuffix)
        hactualNe
    open_terminal_net_bound := by
      intro before openFirst after hsuffix
      obtain ⟨actualSuffix, hactualSuffix, hsuffixMap⟩ :=
        ListMapping.suffix_preimage step hsuffix
      obtain ⟨actualBefore, actualFirst, actualAfter,
        hfull, hbeforeMap, hfirstMap, hafterMap⟩ :=
        ListMapping.cons_split_preimage step
          hsuffixMap.symm
      have hmassSuffix :
          ListSuffix
            (actualBefore ++ actualFirst :: actualAfter)
            compression.blocks := by
        rw [← hfull]
        exact hactualSuffix
      have hactualMem :
          ∀ block ∈
              actualBefore ++ actualFirst :: actualAfter,
            block ∈ compression.blocks := by
        obtain ⟨left, hcompression⟩ := hmassSuffix
        intro block hblock
        rw [hcompression]
        simp [hblock]
      rw [hbeforeMap, ← hfirstMap, hafterMap]
      rw [pc1MassOpenInternal_map_eq
        X step actualBefore actualFirst actualAfter
        (fun block hblock =>
          hstepEntries block
            (hactualMem block hblock))
        (fun block hblock =>
          hstepNet block
            (hactualMem block hblock))
        (fun block hblock =>
          hstepThird block
            (hactualMem block hblock))]
      have htotal :=
        pc1_blocks_suffix_net_bound
          X hdec hm hq hopen capArc W hs hpre order
          (by simpa [compression, retention] using hmassSuffix)
          (by simp)
      have hthird :=
        pc1_blocks_open_third_bound
          X hdec hm hq hopen capArc W hs hpre order
          (by simpa [compression, retention] using hmassSuffix)
      have htotal' :
          PC1GraphBlock.internalNet X
                (actualBefore ++ actualFirst :: actualAfter) +
              PC1GraphBlock.gapNet X compression.trailing ≤
            terminalWeight p
              (decide (I.terminal 0 ∈ W.set))
              (decide (I.terminal 1 ∈ W.set))
              (decide (I.terminal 2 ∈ W.set)) := by
        simpa [p, compression, retention] using htotal
      have hthird' :
          PC1GraphBlock.internalThirdNet X
                (actualFirst :: actualAfter) +
              PC1GraphBlock.gapThirdNet X
                compression.trailing ≤
            if I.terminal 2 ∈ W.set then 1 else 0 := by
        simpa [compression, retention] using hthird
      have hbeta :
          p.beta *
              (PC1GraphBlock.internalThirdNet X
                    (actualFirst :: actualAfter) +
                PC1GraphBlock.gapThirdNet X
                  compression.trailing) ≤
            if I.terminal 2 ∈ W.set then p.beta else 0 := by
        by_cases ht3 : I.terminal 2 ∈ W.set
        · have hcase :
              PC1GraphBlock.internalThirdNet X
                    (actualFirst :: actualAfter) +
                  PC1GraphBlock.gapThirdNet X
                    compression.trailing ≤ 1 := by
            simpa [ht3] using hthird'
          simpa [ht3] using
            (mul_le_mul_of_nonneg_left
              hcase p.beta_nonneg)
        · have hcase :
              PC1GraphBlock.internalThirdNet X
                    (actualFirst :: actualAfter) +
                  PC1GraphBlock.gapThirdNet X
                    compression.trailing ≤ 0 := by
            simpa [ht3] using hthird'
          simpa [ht3] using
            (mul_le_mul_of_nonneg_left
              hcase p.beta_nonneg)
      have hsum := add_le_add htotal' hbeta
      calc
        PC1GraphBlock.internalNet X
                (actualBefore ++ actualFirst :: actualAfter) +
              p.beta *
                PC1GraphBlock.internalThirdNet X
                  (actualFirst :: actualAfter) +
            PC1GraphBlock.gapNet X compression.trailing +
          p.beta *
            PC1GraphBlock.gapThirdNet X
              compression.trailing =
            (PC1GraphBlock.internalNet X
                  (actualBefore ++ actualFirst :: actualAfter) +
                PC1GraphBlock.gapNet X
                  compression.trailing) +
              p.beta *
                (PC1GraphBlock.internalThirdNet X
                      (actualFirst :: actualAfter) +
                  PC1GraphBlock.gapThirdNet X
                    compression.trailing) := by ring
        _ ≤
            terminalWeight p
                (decide (I.terminal 0 ∈ W.set))
                (decide (I.terminal 1 ∈ W.set))
                (decide (I.terminal 2 ∈ W.set)) +
              (if I.terminal 2 ∈ W.set
                then p.beta else 0) := hsum
        _ =
            pc1ThreadBoundary p
              (decide (I.terminal 0 ∈ W.set))
              (decide (I.terminal 1 ∈ W.set))
              (decide (I.terminal 2 ∈ W.set)) := by
          by_cases ht3 : I.terminal 2 ∈ W.set <;>
            simp [pc1ThreadBoundary, ht3]
    violation := by
      have hviolation :=
        pc1_retained_violation
          X hdec hm hq hopen capArc hcapMid W order
      have hexpand :
          compression.expand = retention.retained :=
        compress_expand retention.retained
      rw [← hexpand] at hviolation
      have hrawCompression :=
        PC1GraphBlock.raw_expand_compression
          X capArc hcapMid W hq compression
          hallNodup hallOut
      rw [hrawCompression] at hviolation
      have hrawSteps :
          pc1MassRawIncrement
              (compression.blocks.map step) =
            (compression.blocks.map
              (PC1GraphBlock.blockRaw
                X capArc)).sum := by
        unfold pc1MassRawIncrement
        rw [List.map_map]
        apply congrArg List.sum
        apply List.map_congr_left
        intro block hblock
        simpa [step] using
          pc1MassStepFor_raw
            X hdec hm hq hopen capArc hcapMid hcapThird W
            compression.blocks compression.trailing
            hallNodup hallOut hbudget hblock
      rw [← hrawSteps] at hviolation
      exact hviolation
  }

/-- No strict finite Hoffman obstruction to PC1(d) exists when the
designated mid exit carries no third-commodity flow.  This is the
literal graph-level all-length conclusion. -/
theorem PC1CutWitness.false
    (X : K3FractionalFlow tail head I)
    (hdec : ∀ i,
      PathDecomposition tail head I.source (I.terminal i)
        (I.demand i) (X.commodity i))
    (hm : I.m = 1) (hq : I.q = 1)
    (hopen : I.OpenRegime)
    (capArc : A) (hcapMid : X.Mid capArc)
    (hcapThird : X.commodity 2 capArc = 0)
    (W : PC1CutWitness X capArc)
    {position : A → ℕ}
    (hpre :
      ∀ i S τ,
        OrderedPrefixCrossingAt tail head
          I.source (I.demand i) (X.commodity i)
          position S τ)
    (order : OrderedCut
      (tail := tail) (head := head) position W.set) :
    False :=
  (pc1MassModelOfWitness
    X hdec hm hq hopen capArc hcapMid hcapThird
      W hpre order).infeasible

/-- Geometric form of `PC1CutWitness.false`: an exit whose head cannot
reach the third terminal carries no third commodity by path
decomposition. -/
theorem PC1CutWitness.false_of_head_unreachable
    (X : K3FractionalFlow tail head I)
    (hdec : ∀ i,
      PathDecomposition tail head I.source (I.terminal i)
        (I.demand i) (X.commodity i))
    (hm : I.m = 1) (hq : I.q = 1)
    (hopen : I.OpenRegime)
    (capArc : A) (hcapMid : X.Mid capArc)
    (hhead :
      head capArc ∈
        unreachableRegion
          (tail := tail) (head := head) (I.terminal 2))
    (W : PC1CutWitness X capArc)
    {position : A → ℕ}
    (hpre :
      ∀ i S τ,
        OrderedPrefixCrossingAt tail head
          I.source (I.demand i) (X.commodity i)
          position S τ)
    (order : OrderedCut
      (tail := tail) (head := head) position W.set) :
    False :=
  (pc1MassModelOfWitness
    X hdec hm hq hopen capArc hcapMid
      (pc1_capArc_third_zero X hdec capArc hhead)
      W hpre order).infeasible

/-- The hard lower window is compatible with the literal PC1 upper
profile. -/
theorem pc1Upper_boundsValid
    (X : K3FractionalFlow tail head I)
    (hdec : ∀ i,
      PathDecomposition tail head I.source (I.terminal i)
        (I.demand i) (X.commodity i))
    (capArc : A) (hcapMid : X.Mid capArc) :
    ExtendedBoundsValid X.undiscountedLower
      (pc1Upper X capArc) := by
  classical
  intro a
  refine ⟨X.undiscountedLower_nonneg a, ?_⟩
  intro u hu
  by_cases hac : a = capArc
  · subst a
    simp [pc1Upper] at hu
    subst u
    exact X.undiscountedLower_le_one_of_mid
      hdec capArc hcapMid
  · have hbase :=
      simultaneousCap_boundsValid
        X hdec 1 (I.q + 1)
          (by norm_num) (by
            have := I.one_le_q
            omega)
    exact (hbase a).2 u (by
      simpa [pc1Upper, hac] using hu)

/-- PC1(d) satisfies every extended Hoffman cut inequality.  A failed
cut must use the designated cap (by CAP-M1); it is therefore a literal
`PC1CutWitness`, which the all-length theorem rules out. -/
theorem pc1_q1_cut_of_zero
    (X : K3FractionalFlow tail head I)
    (hdec : ∀ i,
      PathDecomposition tail head I.source (I.terminal i)
        (I.demand i) (X.commodity i))
    (hm : I.m = 1) (hq : I.q = 1)
    (hopen : I.OpenRegime)
    (capArc : A) (hcapMid : X.Mid capArc)
    (hzero : X.commodity 2 capArc = 0) :
    ExtendedHoffmanCutCondition tail head
      X.undiscountedLower (pc1Upper X capArc)
      (absorbedSupply tail head I) := by
  classical
  obtain ⟨position, hinjective, _htopological, hpre⟩ :=
    K3FractionalFlow.prefix_crossing tail head X hdec
  intro S
  by_cases hinfinite :
      ∃ a ∈ outCut tail head S,
        pc1Upper X capArc a = none
  · exact Or.inl hinfinite
  · right
    push Not at hinfinite
    by_contra hcut
    have hviolation :
        (∑ a ∈ outCut tail head S,
            (pc1Upper X capArc a).getD 0) + 1 ≤
          (∑ v ∈ S, absorbedSupply tail head I v) +
            ∑ a ∈ inCut tail head S,
              X.undiscountedLower a := by
      omega
    have hdesignated :
        capArc ∈ outCut tail head S := by
      by_contra hnot
      have hbase :=
        capM1_cut X hdec hm S
      rcases hbase with hbaseInfinite | hbaseCut
      · obtain ⟨a, ha, hnone⟩ := hbaseInfinite
        have hne : a ≠ capArc := by
          intro heq
          subst a
          exact hnot ha
        have hpcNone :
            pc1Upper X capArc a = none := by
          simpa [pc1Upper, hne] using hnone
        exact hinfinite a ha hpcNone
      · have hsum :
            (∑ a ∈ outCut tail head S,
                (pc1Upper X capArc a).getD 0) =
              ∑ a ∈ outCut tail head S,
                (simultaneousCapUpper
                  X 1 (I.q + 1) a).getD 0 := by
          apply Finset.sum_congr rfl
          intro a ha
          have hne : a ≠ capArc := by
            intro heq
            subst a
            exact hnot ha
          simp [pc1Upper, hne]
        rw [hsum] at hviolation
        omega
    let W : PC1CutWitness X capArc := {
      set := S
      finite := by
        intro a ha
        exact hinfinite a ha
      designated_exit := hdesignated
      violation := hviolation }
    let order : OrderedCut
        (tail := tail) (head := head) position W.set :=
      OrderedCut.canonical position hinjective W.set
    exact K3.Q1.PC1CutWitness.false
      X hdec hm hq hopen capArc hcapMid hzero
        W hpre order

/-- Unreachability is sufficient to impose the third-commodity zero. -/
theorem pc1_q1_cut
    (X : K3FractionalFlow tail head I)
    (hdec : ∀ i,
      PathDecomposition tail head I.source (I.terminal i)
        (I.demand i) (X.commodity i))
    (hm : I.m = 1) (hq : I.q = 1)
    (hopen : I.OpenRegime)
    (capArc : A) (hcapMid : X.Mid capArc)
    (hhead :
      head capArc ∈
        unreachableRegion
          (tail := tail) (head := head) (I.terminal 2)) :
    ExtendedHoffmanCutCondition tail head
      X.undiscountedLower (pc1Upper X capArc)
      (absorbedSupply tail head I) :=
  pc1_q1_cut_of_zero X hdec hm hq hopen capArc hcapMid
    (pc1_capArc_third_zero X hdec capArc hhead)

/-- A carrier satisfying the literal PC1(d) optional upper profile. -/
structure PC1CappedCarrier
    (X : K3FractionalFlow tail head I) (capArc : A) where
  carrier : A → ℤ
  bounds :
    ∀ a, X.undiscountedLower a ≤ carrier a ∧
      ∀ u, pc1Upper X capArc a = some u → carrier a ≤ u
  divergence :
    ∀ v, div tail head carrier v = absorbedSupply tail head I v

/-- **Q1 / PC1(d), graph-level all-length theorem.**  In the open
`m=q=1` regime, every mid arc whose head cannot reach terminal three
may be designated with cap one while all other thin/mid CAP-M1 caps
are retained. -/
theorem pc1_q1
    (X : K3FractionalFlow tail head I)
    (hdec : ∀ i,
      PathDecomposition tail head I.source (I.terminal i)
        (I.demand i) (X.commodity i))
    (hm : I.m = 1) (hq : I.q = 1)
    (hopen : I.OpenRegime)
    (capArc : A) (hcapMid : X.Mid capArc)
    (hhead :
      head capArc ∈
        unreachableRegion
          (tail := tail) (head := head) (I.terminal 2)) :
    Nonempty (PC1CappedCarrier X capArc) := by
  classical
  obtain ⟨n, hn⟩ :=
    extendedBoundedTransshipment_of_cut tail head
      (pc1Upper_boundsValid X hdec capArc hcapMid)
      (absorbedSupply_sum_zero
        (tail := tail) (head := head) (I := I))
      (pc1_q1_cut
        X hdec hm hq hopen capArc hcapMid hhead)
  exact ⟨{
    carrier := n
    bounds := hn.1
    divergence := hn.2 }⟩

end K3.Q1

end Msverify

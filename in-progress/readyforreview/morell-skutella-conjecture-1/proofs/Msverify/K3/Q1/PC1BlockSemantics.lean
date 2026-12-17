/-
# PC1BlockSemantics.lean — literal PC1 graph blocks as mass steps

This file aggregates consecutive literal exit arcs, proves both ordinary
and group-3-thread gap inequalities from the graph bounds, and converts
each maximal entry run into the proof-independent `PC1MassStep` used by
the all-length recurrence.
-/
import Msverify.K3.Q1.PC1Graph
import Msverify.K3.Q1.BlockFrameSemantics

namespace Msverify

open K3Instance K3FractionalFlow

variable {V A : Type*} [Fintype V] [Fintype A]
variable [DecidableEq V] [DecidableEq A]
variable {tail head : A → V}
variable {I : K3Instance tail head}

namespace K3.Q1

namespace PC1GraphBlock

noncomputable def gapNet
    (X : K3FractionalFlow tail head I) (arcs : List A) : ℝ :=
  -(arcs.map X.q1TotalMass).sum

noncomputable def gapThirdNet
    (X : K3FractionalFlow tail head I) (arcs : List A) : ℝ :=
  -(arcs.map X.q1Mass3).sum

noncomputable def blockNet
    (X : K3FractionalFlow tail head I)
    (block : RunBlock (GroupedEntry p) A) : ℝ :=
  gapNet X block.gap + GroupedRun.totalMass block.entries

noncomputable def blockThirdNet
    (X : K3FractionalFlow tail head I)
    (block : RunBlock (GroupedEntry p) A) : ℝ :=
  gapThirdNet X block.gap + GroupedRun.thirdMass block.entries

noncomputable def internalNet
    (X : K3FractionalFlow tail head I) :
    List (RunBlock (GroupedEntry p) A) → ℝ
  | [] => 0
  | first :: rest =>
      GroupedRun.totalMass first.entries +
        (rest.map (blockNet X)).sum

noncomputable def internalThirdNet
    (X : K3FractionalFlow tail head I) :
    List (RunBlock (GroupedEntry p) A) → ℝ
  | [] => 0
  | first :: rest =>
      GroupedRun.thirdMass first.entries +
        (rest.map (blockThirdNet X)).sum

noncomputable def blockRaw
    (X : K3FractionalFlow tail head I) (capArc : A)
    (block : RunBlock (GroupedEntry p) A) : ℤ :=
  (block.entries.map
      (fun entry => (entry.kind.target : ℤ))).sum -
    (pc1GraphGap X capArc block.gap).raw

theorem gap_sublist_all
    {blocks : List (RunBlock (GroupedEntry p) A)}
    {trailing : List A}
    {block : RunBlock (GroupedEntry p) A}
    (hmem : block ∈ blocks) :
    List.Sublist block.gap
      (blocks.flatMap RunBlock.gap ++ trailing) := by
  obtain ⟨before, after, hblocks⟩ :=
    List.mem_iff_append.mp hmem
  rw [hblocks]
  simp only [List.flatMap_append, List.flatMap_cons]
  have htail :
      List.Sublist block.gap
        (block.gap ++
          after.flatMap RunBlock.gap ++ trailing) := by
    simpa [List.append_assoc] using
      (List.sublist_append_left block.gap
        (after.flatMap RunBlock.gap ++ trailing))
  have hwhole :
      List.Sublist
        (block.gap ++
          after.flatMap RunBlock.gap ++ trailing)
        (before.flatMap RunBlock.gap ++
          block.gap ++
          after.flatMap RunBlock.gap ++ trailing) := by
    simpa [List.append_assoc] using
      (List.sublist_append_right
        (before.flatMap RunBlock.gap)
        (block.gap ++
          after.flatMap RunBlock.gap ++ trailing))
  simpa [List.append_assoc] using htail.trans hwhole

theorem gap_nodup
    {blocks : List (RunBlock (GroupedEntry p) A)}
    {trailing : List A}
    (hall :
      (blocks.flatMap RunBlock.gap ++ trailing).Nodup)
    {block : RunBlock (GroupedEntry p) A}
    (hmem : block ∈ blocks) :
    block.gap.Nodup :=
  hall.sublist (gap_sublist_all hmem)

theorem gap_out
    {blocks : List (RunBlock (GroupedEntry p) A)}
    {trailing : List A}
    (hall :
      ∀ a ∈ blocks.flatMap RunBlock.gap ++ trailing,
        a ∈ outCut tail head S)
    {block : RunBlock (GroupedEntry p) A}
    (hmem : block ∈ blocks) :
    ∀ a ∈ block.gap, a ∈ outCut tail head S := by
  intro a ha
  exact hall a ((gap_sublist_all hmem).mem ha)

theorem trailing_nodup
    {blocks : List (RunBlock (GroupedEntry p) A)}
    {trailing : List A}
    (hall :
      (blocks.flatMap RunBlock.gap ++ trailing).Nodup) :
    trailing.Nodup :=
  hall.of_append_right

theorem trailing_out
    {blocks : List (RunBlock (GroupedEntry p) A)}
    {trailing : List A}
    (hall :
      ∀ a ∈ blocks.flatMap RunBlock.gap ++ trailing,
        a ∈ outCut tail head S) :
    ∀ a ∈ trailing, a ∈ outCut tail head S := by
  intro a ha
  exact hall a (by simp [ha])

theorem ordinary_gap_le
    (X : K3FractionalFlow tail head I)
    (hm : I.m = 1) (hq : I.q = 1)
    (hopen : I.OpenRegime)
    (capArc : A) (hcapMid : X.Mid capArc)
    (W : PC1CutWitness X capArc)
    {arcs : List A} (hnodup : arcs.Nodup)
    (hout : ∀ a ∈ arcs, a ∈ outCut tail head W.set) :
    -(pc1GraphGap X capArc arcs).ordinaryCost
        (I.q1Parameters hm hq hopen) ≤
      gapNet X arcs := by
  have hcost :=
    pc1GraphGap_ordinaryCost
      (I.q1Parameters hm hq hopen) X capArc hnodup
  have hsum :
      (arcs.map X.q1TotalMass).sum ≤
        (arcs.map
          (pc1ArcOrdinaryCost
            (I.q1Parameters hm hq hopen) X capArc)).sum := by
    apply List.sum_le_sum
    intro a ha
    exact (q1TotalMass_lt_pc1ArcOrdinaryCost
      X hm hq hopen capArc hcapMid W (hout a ha)).le
  unfold gapNet
  rw [hcost]
  linarith

theorem open_gap_le
    (X : K3FractionalFlow tail head I)
    (hdec : ∀ i,
      PathDecomposition tail head I.source (I.terminal i)
        (I.demand i) (X.commodity i))
    (hm : I.m = 1) (hq : I.q = 1)
    (hopen : I.OpenRegime)
    (capArc : A) (hcapMid : X.Mid capArc)
    (hcapThird : X.commodity 2 capArc = 0)
    (W : PC1CutWitness X capArc)
    {arcs : List A} (hnodup : arcs.Nodup)
    (hout : ∀ a ∈ arcs, a ∈ outCut tail head W.set) :
    -(pc1GraphGap X capArc arcs).openCost
        (I.q1Parameters hm hq hopen) ≤
      gapNet X arcs +
        (I.q1Parameters hm hq hopen).beta *
          gapThirdNet X arcs := by
  let p := I.q1Parameters hm hq hopen
  have hcost :=
    pc1GraphGap_openCost p X capArc hnodup
  have hsum :
      (arcs.map (fun a =>
          X.q1TotalMass a + p.beta * X.q1Mass3 a)).sum ≤
        (arcs.map (pc1ArcOpenCost p X capArc)).sum := by
    apply List.sum_le_sum
    intro a ha
    exact (q1OpenMass_lt_pc1ArcOpenCost
      X hdec hm hq hopen capArc hcapMid
        hcapThird W (hout a ha)).le
  have hsplit :
      (arcs.map (fun a =>
          X.q1TotalMass a + p.beta * X.q1Mass3 a)).sum =
        (arcs.map X.q1TotalMass).sum +
          p.beta * (arcs.map X.q1Mass3).sum := by
    rw [List.sum_map_add]
    simp_rw [List.sum_map_mul_left]
  unfold gapNet gapThirdNet
  change
    -(pc1GraphGap X capArc arcs).openCost p ≤
      -(arcs.map X.q1TotalMass).sum +
        p.beta * -(arcs.map X.q1Mass3).sum
  rw [hcost]
  rw [hsplit] at hsum
  linarith

theorem gap_raw_pos
    (X : K3FractionalFlow tail head I)
    (capArc : A) (hcapMid : X.Mid capArc)
    (W : PC1CutWitness X capArc)
    {arcs : List A} (hne : arcs ≠ [])
    (hout : ∀ a ∈ arcs, a ∈ outCut tail head W.set) :
    0 < (pc1GraphGap X capArc arcs).raw := by
  obtain ⟨first, rest, rfl⟩ :=
    List.exists_cons_of_ne_nil hne
  have hfirstOut :=
    hout first (by simp)
  by_cases hcap : first = capArc
  · subst first
    simp [pc1GraphGap, PC1Gap.raw]
  · have hclass :=
      W.exit_thin_or_mid X capArc hcapMid first hfirstOut
    by_cases hthin : X.Thin first
    · simp [pc1GraphGap, PC1Gap.raw,
        hcap, Ne.symm hcap, hthin]
    · have _hmid : X.Mid first :=
        hclass.resolve_left hthin
      simp [pc1GraphGap, PC1Gap.raw,
        hcap, Ne.symm hcap, hthin]

end PC1GraphBlock

/-- A fixed positive grouped entry used only in the unreachable
nonmember branch of the total block-to-step function. -/
noncomputable def pc1DummyEntry (p : Parameters) : GroupedEntry p where
  kind := .a1
  mass12 := 1 + p.alpha + p.beta / 2
  mass3 := 0
  mass12_nonneg := by
    linarith [p.alpha_pos, p.beta_pos]
  mass3_nonneg := by norm_num
  mass12_box := by linarith [p.beta_pos]
  mass3_box := by norm_num
  entry_row := by
    simp [EntryKind.isAnchor, EntryKind.target]
    linarith [p.beta_pos]

/-- Total conversion function.  On actual compressed blocks it uses the
literal graph inequalities; the dummy branch only makes the function
total and is never selected by `List.map`. -/
noncomputable def pc1MassStepFor
    (X : K3FractionalFlow tail head I)
    (hdec : ∀ i,
      PathDecomposition tail head I.source (I.terminal i)
        (I.demand i) (X.commodity i))
    (hm : I.m = 1) (hq : I.q = 1)
    (hopen : I.OpenRegime)
    (capArc : A) (hcapMid : X.Mid capArc)
    (hcapThird : X.commodity 2 capArc = 0)
    (W : PC1CutWitness X capArc)
    (blocks : List
      (RunBlock
        (GroupedEntry (I.q1Parameters hm hq hopen)) A))
    (trailing : List A)
    (hallNodup :
      (blocks.flatMap RunBlock.gap ++ trailing).Nodup)
    (hallOut :
      ∀ a ∈ blocks.flatMap RunBlock.gap ++ trailing,
        a ∈ outCut tail head W.set)
    (hbudget :
      ∀ block ∈ blocks,
        GroupedRun.thirdMass block.entries ≤ 1)
    (block : RunBlock
      (GroupedEntry (I.q1Parameters hm hq hopen)) A) :
    PC1MassStep (I.q1Parameters hm hq hopen) := by
  classical
  by_cases hmem : block ∈ blocks
  · have hnodup :=
      PC1GraphBlock.gap_nodup hallNodup hmem
    have hout :=
      PC1GraphBlock.gap_out hallOut hmem
    exact {
      gap := pc1GraphGap X capArc block.gap
      gapNet := PC1GraphBlock.gapNet X block.gap
      gapThirdNet := PC1GraphBlock.gapThirdNet X block.gap
      ordinary_gap_le_net :=
        PC1GraphBlock.ordinary_gap_le
          X hm hq hopen capArc hcapMid W hnodup hout
      open_gap_le_net :=
        PC1GraphBlock.open_gap_le
          X hdec hm hq hopen capArc hcapMid
            hcapThird W hnodup hout
      entries := block.entries
      entries_ne_nil := block.entries_ne_nil
      group3_budget := hbudget block hmem }
  · exact {
      gap := ⟨0, 0, false⟩
      gapNet := 0
      gapThirdNet := 0
      ordinary_gap_le_net := by
        simp [PC1Gap.ordinaryCost]
      open_gap_le_net := by
        simp [PC1Gap.openCost, PC1Gap.ordinaryCost]
      entries := [pc1DummyEntry (I.q1Parameters hm hq hopen)]
      entries_ne_nil := by simp
      group3_budget := by
        simp [GroupedRun.thirdMass, pc1DummyEntry] }

@[simp] theorem pc1MassStepFor_gap
    (X : K3FractionalFlow tail head I)
    (hdec : ∀ i,
      PathDecomposition tail head I.source (I.terminal i)
        (I.demand i) (X.commodity i))
    (hm : I.m = 1) (hq : I.q = 1)
    (hopen : I.OpenRegime)
    (capArc : A) (hcapMid : X.Mid capArc)
    (hcapThird : X.commodity 2 capArc = 0)
    (W : PC1CutWitness X capArc)
    (blocks : List
      (RunBlock
        (GroupedEntry (I.q1Parameters hm hq hopen)) A))
    (trailing : List A)
    (hallNodup :
      (blocks.flatMap RunBlock.gap ++ trailing).Nodup)
    (hallOut :
      ∀ a ∈ blocks.flatMap RunBlock.gap ++ trailing,
        a ∈ outCut tail head W.set)
    (hbudget :
      ∀ block ∈ blocks,
        GroupedRun.thirdMass block.entries ≤ 1)
    {block : RunBlock
      (GroupedEntry (I.q1Parameters hm hq hopen)) A}
    (hmem : block ∈ blocks) :
    (pc1MassStepFor X hdec hm hq hopen capArc hcapMid
      hcapThird W blocks trailing hallNodup hallOut hbudget
        block).gap =
        pc1GraphGap X capArc block.gap := by
  simp [pc1MassStepFor, hmem]

@[simp] theorem pc1MassStepFor_entries
    (X : K3FractionalFlow tail head I)
    (hdec : ∀ i,
      PathDecomposition tail head I.source (I.terminal i)
        (I.demand i) (X.commodity i))
    (hm : I.m = 1) (hq : I.q = 1)
    (hopen : I.OpenRegime)
    (capArc : A) (hcapMid : X.Mid capArc)
    (hcapThird : X.commodity 2 capArc = 0)
    (W : PC1CutWitness X capArc)
    (blocks : List
      (RunBlock
        (GroupedEntry (I.q1Parameters hm hq hopen)) A))
    (trailing : List A)
    (hallNodup :
      (blocks.flatMap RunBlock.gap ++ trailing).Nodup)
    (hallOut :
      ∀ a ∈ blocks.flatMap RunBlock.gap ++ trailing,
        a ∈ outCut tail head W.set)
    (hbudget :
      ∀ block ∈ blocks,
        GroupedRun.thirdMass block.entries ≤ 1)
    {block : RunBlock
      (GroupedEntry (I.q1Parameters hm hq hopen)) A}
    (hmem : block ∈ blocks) :
    (pc1MassStepFor X hdec hm hq hopen capArc hcapMid
      hcapThird W blocks trailing hallNodup hallOut hbudget
        block).entries =
        block.entries := by
  simp [pc1MassStepFor, hmem]

@[simp] theorem pc1MassStepFor_net
    (X : K3FractionalFlow tail head I)
    (hdec : ∀ i,
      PathDecomposition tail head I.source (I.terminal i)
        (I.demand i) (X.commodity i))
    (hm : I.m = 1) (hq : I.q = 1)
    (hopen : I.OpenRegime)
    (capArc : A) (hcapMid : X.Mid capArc)
    (hcapThird : X.commodity 2 capArc = 0)
    (W : PC1CutWitness X capArc)
    (blocks : List
      (RunBlock
        (GroupedEntry (I.q1Parameters hm hq hopen)) A))
    (trailing : List A)
    (hallNodup :
      (blocks.flatMap RunBlock.gap ++ trailing).Nodup)
    (hallOut :
      ∀ a ∈ blocks.flatMap RunBlock.gap ++ trailing,
        a ∈ outCut tail head W.set)
    (hbudget :
      ∀ block ∈ blocks,
        GroupedRun.thirdMass block.entries ≤ 1)
    {block : RunBlock
      (GroupedEntry (I.q1Parameters hm hq hopen)) A}
    (hmem : block ∈ blocks) :
    (pc1MassStepFor X hdec hm hq hopen capArc hcapMid
      hcapThird W blocks trailing hallNodup hallOut hbudget
        block).net =
      PC1GraphBlock.blockNet X block := by
  simp [pc1MassStepFor, hmem, PC1MassStep.net,
    PC1GraphBlock.blockNet]

@[simp] theorem pc1MassStepFor_thirdNet
    (X : K3FractionalFlow tail head I)
    (hdec : ∀ i,
      PathDecomposition tail head I.source (I.terminal i)
        (I.demand i) (X.commodity i))
    (hm : I.m = 1) (hq : I.q = 1)
    (hopen : I.OpenRegime)
    (capArc : A) (hcapMid : X.Mid capArc)
    (hcapThird : X.commodity 2 capArc = 0)
    (W : PC1CutWitness X capArc)
    (blocks : List
      (RunBlock
        (GroupedEntry (I.q1Parameters hm hq hopen)) A))
    (trailing : List A)
    (hallNodup :
      (blocks.flatMap RunBlock.gap ++ trailing).Nodup)
    (hallOut :
      ∀ a ∈ blocks.flatMap RunBlock.gap ++ trailing,
        a ∈ outCut tail head W.set)
    (hbudget :
      ∀ block ∈ blocks,
        GroupedRun.thirdMass block.entries ≤ 1)
    {block : RunBlock
      (GroupedEntry (I.q1Parameters hm hq hopen)) A}
    (hmem : block ∈ blocks) :
    (pc1MassStepFor X hdec hm hq hopen capArc hcapMid
      hcapThird W blocks trailing hallNodup hallOut hbudget
        block).thirdNet =
      PC1GraphBlock.blockThirdNet X block := by
  simp [pc1MassStepFor, hmem, PC1MassStep.thirdNet,
    PC1GraphBlock.blockThirdNet]

@[simp] theorem pc1MassStepFor_raw
    (X : K3FractionalFlow tail head I)
    (hdec : ∀ i,
      PathDecomposition tail head I.source (I.terminal i)
        (I.demand i) (X.commodity i))
    (hm : I.m = 1) (hq : I.q = 1)
    (hopen : I.OpenRegime)
    (capArc : A) (hcapMid : X.Mid capArc)
    (hcapThird : X.commodity 2 capArc = 0)
    (W : PC1CutWitness X capArc)
    (blocks : List
      (RunBlock
        (GroupedEntry (I.q1Parameters hm hq hopen)) A))
    (trailing : List A)
    (hallNodup :
      (blocks.flatMap RunBlock.gap ++ trailing).Nodup)
    (hallOut :
      ∀ a ∈ blocks.flatMap RunBlock.gap ++ trailing,
        a ∈ outCut tail head W.set)
    (hbudget :
      ∀ block ∈ blocks,
        GroupedRun.thirdMass block.entries ≤ 1)
    {block : RunBlock
      (GroupedEntry (I.q1Parameters hm hq hopen)) A}
    (hmem : block ∈ blocks) :
    ((GroupedRun.counts
        (pc1MassStepFor X hdec hm hq hopen capArc hcapMid
          hcapThird W blocks trailing hallNodup hallOut hbudget
            block).entries).target : ℤ) -
        ((pc1MassStepFor X hdec hm hq hopen capArc hcapMid
          hcapThird W blocks trailing hallNodup hallOut hbudget
            block).gap.raw : ℤ) =
      PC1GraphBlock.blockRaw X capArc block := by
  rw [pc1MassStepFor_entries
    X hdec hm hq hopen capArc hcapMid hcapThird W
      blocks trailing hallNodup hallOut hbudget hmem]
  rw [pc1MassStepFor_gap
    X hdec hm hq hopen capArc hcapMid hcapThird W
      blocks trailing hallNodup hallOut hbudget hmem]
  unfold PC1GraphBlock.blockRaw
  rw [GroupedRun.counts_target_eq_sum]

/-- The recurrence's Boolean star flag is exactly membership of the
literal designated arc in the concatenated graph gaps. -/
theorem pc1StarSeen_map_eq
    {p : Parameters}
    (capArc : A)
    (step :
      RunBlock (GroupedEntry p) A → PC1MassStep p)
    (blocks : List (RunBlock (GroupedEntry p) A))
    (hstar :
      ∀ block ∈ blocks,
        (step block).gap.star =
          decide (capArc ∈ block.gap)) :
    pc1StarSeen
        ((blocks.map step).map PC1MassStep.ordered) =
      decide
        (capArc ∈ blocks.flatMap RunBlock.gap) := by
  induction blocks with
  | nil =>
      simp [pc1StarSeen]
  | cons block rest ih =>
      have hblock :=
        hstar block (by simp)
      have hrest :
          ∀ block ∈ rest,
            (step block).gap.star =
              decide (capArc ∈ block.gap) := by
        intro later hlater
        exact hstar later (by simp [hlater])
      specialize ih hrest
      unfold pc1StarSeen at ih ⊢
      simp only [List.map_cons, List.any_cons,
        PC1MassStep.ordered, List.flatMap_cons]
      rw [hblock, ih]
      simp

/-- Mapping literal blocks to mass steps preserves the ordinary
internal mass exactly. -/
theorem pc1MassOrdinaryInternal_map_eq
    {p : Parameters}
    (X : K3FractionalFlow tail head I)
    (step :
      RunBlock (GroupedEntry p) A → PC1MassStep p)
    (blocks : List (RunBlock (GroupedEntry p) A))
    (hentries :
      ∀ block ∈ blocks,
        (step block).entries = block.entries)
    (hnet :
      ∀ block ∈ blocks,
        (step block).net =
          PC1GraphBlock.blockNet X block) :
    pc1MassOrdinaryInternal (blocks.map step) =
      PC1GraphBlock.internalNet X blocks := by
  cases blocks with
  | nil =>
      simp [pc1MassOrdinaryInternal,
        PC1GraphBlock.internalNet]
  | cons first rest =>
      have hfirst :=
        hentries first (by simp)
      have hrest :
          (rest.map step).map PC1MassStep.net =
            rest.map (PC1GraphBlock.blockNet X) := by
        rw [List.map_map]
        apply List.map_congr_left
        intro block hblock
        exact hnet block (by simp [hblock])
      simp only [List.map_cons, pc1MassOrdinaryInternal,
        PC1GraphBlock.internalNet]
      rw [hfirst, hrest]

/-- Mapping literal blocks to mass steps preserves the group-3
internal mass exactly. -/
theorem pc1MassThirdInternal_map_eq
    {p : Parameters}
    (X : K3FractionalFlow tail head I)
    (step :
      RunBlock (GroupedEntry p) A → PC1MassStep p)
    (blocks : List (RunBlock (GroupedEntry p) A))
    (hentries :
      ∀ block ∈ blocks,
        (step block).entries = block.entries)
    (hthird :
      ∀ block ∈ blocks,
        (step block).thirdNet =
          PC1GraphBlock.blockThirdNet X block) :
    (match blocks.map step with
      | [] => 0
      | first :: rest =>
          GroupedRun.thirdMass first.entries +
            (rest.map PC1MassStep.thirdNet).sum) =
      PC1GraphBlock.internalThirdNet X blocks := by
  cases blocks with
  | nil =>
      simp [PC1GraphBlock.internalThirdNet]
  | cons first rest =>
      have hfirst :=
        hentries first (by simp)
      have hrest :
          (rest.map step).map PC1MassStep.thirdNet =
            rest.map (PC1GraphBlock.blockThirdNet X) := by
        rw [List.map_map]
        apply List.map_congr_left
        intro block hblock
        exact hthird block (by simp [hblock])
      simp only [List.map_cons,
        PC1GraphBlock.internalThirdNet]
      rw [hfirst, hrest]

/-- The mass assigned to a terminal thread is exactly the ordinary
internal net from the beginning of the surrounding suffix, plus `β`
times the group-3 internal net beginning at the designated opening
block. -/
theorem pc1MassOpenInternal_map_eq
    {p : Parameters}
    (X : K3FractionalFlow tail head I)
    (step :
      RunBlock (GroupedEntry p) A → PC1MassStep p)
    (before : List (RunBlock (GroupedEntry p) A))
    (openFirst : RunBlock (GroupedEntry p) A)
    (after : List (RunBlock (GroupedEntry p) A))
    (hentries :
      ∀ block ∈ before ++ openFirst :: after,
        (step block).entries = block.entries)
    (hnet :
      ∀ block ∈ before ++ openFirst :: after,
        (step block).net =
          PC1GraphBlock.blockNet X block)
    (hthird :
      ∀ block ∈ before ++ openFirst :: after,
        (step block).thirdNet =
          PC1GraphBlock.blockThirdNet X block) :
    pc1MassOpenInternal
        (before.map step) (step openFirst) (after.map step) =
      PC1GraphBlock.internalNet X
          (before ++ openFirst :: after) +
        p.beta *
          PC1GraphBlock.internalThirdNet X
            (openFirst :: after) := by
  have hopenEntries :
      (step openFirst).entries = openFirst.entries :=
    hentries openFirst (by simp)
  have hopenNet :
      (step openFirst).net =
        PC1GraphBlock.blockNet X openFirst :=
    hnet openFirst (by simp)
  have hopenGap :
      (step openFirst).gapNet =
        PC1GraphBlock.gapNet X openFirst.gap := by
    unfold PC1MassStep.net PC1GraphBlock.blockNet at hopenNet
    rw [hopenEntries] at hopenNet
    linarith
  have hbeforeEntries :
      ∀ block ∈ before,
        (step block).entries = block.entries := by
    intro block hblock
    exact hentries block (by simp [hblock])
  have hbeforeNet :
      ∀ block ∈ before,
        (step block).net =
          PC1GraphBlock.blockNet X block := by
    intro block hblock
    exact hnet block (by simp [hblock])
  have hbeforeMass :=
    pc1MassOrdinaryInternal_map_eq
      X step before hbeforeEntries hbeforeNet
  have hafterCombined :
      (after.map (fun block =>
          (step block).net +
            p.beta * (step block).thirdNet)).sum =
        (after.map (fun block =>
          PC1GraphBlock.blockNet X block +
            p.beta *
              PC1GraphBlock.blockThirdNet X block)).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro block hblock
    rw [hnet block (by simp [hblock]),
      hthird block (by simp [hblock])]
  have hafterSplit :
      (after.map (fun block =>
          PC1GraphBlock.blockNet X block +
            p.beta *
              PC1GraphBlock.blockThirdNet X block)).sum =
        (after.map (PC1GraphBlock.blockNet X)).sum +
          p.beta *
            (after.map
              (PC1GraphBlock.blockThirdNet X)).sum := by
    rw [List.sum_map_add]
    simp_rw [List.sum_map_mul_left]
  have hafter :
      ((after.map step).map (fun actual =>
          actual.net +
            p.beta * actual.thirdNet)).sum =
        (after.map (PC1GraphBlock.blockNet X)).sum +
          p.beta *
            (after.map
              (PC1GraphBlock.blockThirdNet X)).sum := by
    simpa [List.map_map, Function.comp_def] using
      hafterCombined.trans hafterSplit
  cases before with
  | nil =>
      unfold pc1MassOpenInternal
      rw [if_pos (by simp), hopenEntries, hafter]
      simp [pc1MassOrdinaryInternal,
        PC1GraphBlock.internalNet,
        PC1GraphBlock.internalThirdNet]
      ring
  | cons first rest =>
      unfold pc1MassOpenInternal
      rw [if_neg (by simp)]
      rw [hbeforeMass, hopenEntries, hopenGap, hafter]
      simp [PC1GraphBlock.internalNet,
        PC1GraphBlock.internalThirdNet,
        PC1GraphBlock.blockNet,
        List.map_append, List.sum_append]
      ring

namespace PC1GraphBlock

theorem sum_map_neg_real (f : A → ℝ) (arcs : List A) :
    (arcs.map (fun a => -f a)).sum =
      -((arcs.map f).sum) := by
  induction arcs with
  | nil => simp
  | cons a rest ih =>
      simp at ih ⊢
      linarith

theorem net_expand_block
    (X : K3FractionalFlow tail head I)
    (block : RunBlock (GroupedEntry p) A) :
    PC1GraphWord.net X block.expand = blockNet X block := by
  simp [PC1GraphWord.net, RunBlock.expand,
    PC1GraphWord.atomNet, blockNet, gapNet,
    GroupedRun.totalMass, List.map_map,
    Function.comp_def, List.sum_append]
  exact sum_map_neg_real X.q1TotalMass block.gap

theorem third_expand_block
    (X : K3FractionalFlow tail head I)
    (block : RunBlock (GroupedEntry p) A) :
    PC1GraphWord.third X block.expand =
      blockThirdNet X block := by
  simp [PC1GraphWord.third, RunBlock.expand,
    PC1GraphWord.atomThird, blockThirdNet, gapThirdNet,
    GroupedRun.thirdMass, List.map_map,
    Function.comp_def, List.sum_append]
  exact sum_map_neg_real X.q1Mass3 block.gap

theorem net_expand_blocks
    (X : K3FractionalFlow tail head I)
    (blocks : List (RunBlock (GroupedEntry p) A)) :
    PC1GraphWord.net X (blocks.flatMap RunBlock.expand) =
      (blocks.map (blockNet X)).sum := by
  induction blocks with
  | nil => simp [PC1GraphWord.net]
  | cons block rest ih =>
      rw [List.flatMap_cons, PC1GraphWord.net_append,
        net_expand_block, ih]
      simp

theorem third_expand_blocks
    (X : K3FractionalFlow tail head I)
    (blocks : List (RunBlock (GroupedEntry p) A)) :
    PC1GraphWord.third X (blocks.flatMap RunBlock.expand) =
      (blocks.map (blockThirdNet X)).sum := by
  induction blocks with
  | nil => simp [PC1GraphWord.third]
  | cons block rest ih =>
      rw [List.flatMap_cons, PC1GraphWord.third_append,
        third_expand_block, ih]
      simp

theorem net_expand_compression
    (X : K3FractionalFlow tail head I)
    (compression : RunCompression (GroupedEntry p) A) :
    PC1GraphWord.net X compression.expand =
      (compression.blocks.map (blockNet X)).sum +
        gapNet X compression.trailing := by
  rw [RunCompression.expand, PC1GraphWord.net_append,
    net_expand_blocks]
  simp [PC1GraphWord.net, PC1GraphWord.atomNet,
    gapNet, List.map_map, Function.comp_def]
  exact sum_map_neg_real X.q1TotalMass compression.trailing

theorem third_expand_compression
    (X : K3FractionalFlow tail head I)
    (compression : RunCompression (GroupedEntry p) A) :
    PC1GraphWord.third X compression.expand =
      (compression.blocks.map (blockThirdNet X)).sum +
        gapThirdNet X compression.trailing := by
  rw [RunCompression.expand, PC1GraphWord.third_append,
    third_expand_blocks]
  simp [PC1GraphWord.third, PC1GraphWord.atomThird,
    gapThirdNet, List.map_map, Function.comp_def]
  exact sum_map_neg_real X.q1Mass3 compression.trailing

theorem net_internal_expand
    (X : K3FractionalFlow tail head I)
    (first : RunBlock (GroupedEntry p) A)
    (rest : List (RunBlock (GroupedEntry p) A)) :
    PC1GraphWord.net X
        (first.entries.map RunAtom.entry ++
          rest.flatMap RunBlock.expand) =
      internalNet X (first :: rest) := by
  rw [PC1GraphWord.net_append, net_expand_blocks]
  simp [PC1GraphWord.net, PC1GraphWord.atomNet,
    internalNet, GroupedRun.totalMass,
    List.map_map, Function.comp_def]

theorem third_internal_expand
    (X : K3FractionalFlow tail head I)
    (first : RunBlock (GroupedEntry p) A)
    (rest : List (RunBlock (GroupedEntry p) A)) :
    PC1GraphWord.third X
        (first.entries.map RunAtom.entry ++
          rest.flatMap RunBlock.expand) =
      internalThirdNet X (first :: rest) := by
  rw [PC1GraphWord.third_append, third_expand_blocks]
  simp [PC1GraphWord.third, PC1GraphWord.atomThird,
    internalThirdNet, GroupedRun.thirdMass,
    List.map_map, Function.comp_def]

/-- Exact raw integer value of one literal graph block. -/
theorem raw_expand_block
    (X : K3FractionalFlow tail head I)
    (capArc : A) (hcapMid : X.Mid capArc)
    (W : PC1CutWitness X capArc)
    (hq : I.q = 1)
    (block : RunBlock (GroupedEntry p) A)
    (hnodup : block.gap.Nodup)
    (hout :
      ∀ a ∈ block.gap,
        a ∈ outCut tail head W.set) :
    PC1GraphWord.raw X capArc block.expand =
      blockRaw X capArc block := by
  rw [RunBlock.expand, PC1GraphWord.raw_append]
  have hgap :=
    pc1GraphGap_raw
      X capArc hcapMid W hq hnodup hout
  have hexits :
      PC1GraphWord.raw (p := p) X capArc
          (block.gap.map
            (fun a =>
              (RunAtom.exit a :
                PC1GraphWord.Atom p A))) =
        -(pc1GraphGap X capArc block.gap).raw := by
    simp [PC1GraphWord.raw,
      PC1GraphWord.atomRaw, List.map_map,
      Function.comp_def]
    rw [hgap]
    induction block.gap with
    | nil => simp
    | cons a rest ih =>
        simp at ih ⊢
        omega
  have hentries :
      PC1GraphWord.raw X capArc
          (block.entries.map RunAtom.entry) =
        (block.entries.map
          (fun entry => (entry.kind.target : ℤ))).sum := by
    simp [PC1GraphWord.raw,
      PC1GraphWord.atomRaw, List.map_map,
      Function.comp_def]
  rw [hexits, hentries]
  unfold blockRaw
  ring

/-- Exact raw integer value of a list of literal blocks. -/
theorem raw_expand_blocks
    (X : K3FractionalFlow tail head I)
    (capArc : A) (hcapMid : X.Mid capArc)
    (W : PC1CutWitness X capArc)
    (hq : I.q = 1)
    (blocks : List (RunBlock (GroupedEntry p) A))
    (trailing : List A)
    (hallNodup :
      (blocks.flatMap RunBlock.gap ++ trailing).Nodup)
    (hallOut :
      ∀ a ∈ blocks.flatMap RunBlock.gap ++ trailing,
        a ∈ outCut tail head W.set) :
    PC1GraphWord.raw X capArc
        (blocks.flatMap RunBlock.expand) =
      (blocks.map (blockRaw X capArc)).sum := by
  induction blocks with
  | nil =>
      simp [PC1GraphWord.raw]
  | cons block rest ih =>
      have hblockMem : block ∈ block :: rest := by simp
      have hblockNodup :
          block.gap.Nodup :=
        gap_nodup hallNodup hblockMem
      have hblockOut :
          ∀ a ∈ block.gap,
            a ∈ outCut tail head W.set :=
        gap_out hallOut hblockMem
      have hrestNodup :
          (rest.flatMap RunBlock.gap ++ trailing).Nodup := by
        have hform :
            (block.gap ++
              (rest.flatMap RunBlock.gap ++ trailing)).Nodup := by
          simpa [List.flatMap_cons,
            List.append_assoc] using hallNodup
        exact hform.of_append_right
      have hrestOut :
          ∀ a ∈ rest.flatMap RunBlock.gap ++ trailing,
            a ∈ outCut tail head W.set := by
        intro a ha
        exact hallOut a (by
          simp only [List.flatMap_cons]
          simp [ha])
      specialize ih hrestNodup hrestOut
      rw [List.flatMap_cons,
        PC1GraphWord.raw_append,
        raw_expand_block X capArc hcapMid W hq
          block hblockNodup hblockOut,
        ih]
      simp

/-- Exact raw integer value of the full compressed literal word. -/
theorem raw_expand_compression
    (X : K3FractionalFlow tail head I)
    (capArc : A) (hcapMid : X.Mid capArc)
    (W : PC1CutWitness X capArc)
    (hq : I.q = 1)
    (compression :
      RunCompression (GroupedEntry p) A)
    (hallNodup :
      (compression.blocks.flatMap RunBlock.gap ++
        compression.trailing).Nodup)
    (hallOut :
      ∀ a ∈ compression.blocks.flatMap RunBlock.gap ++
          compression.trailing,
        a ∈ outCut tail head W.set) :
    PC1GraphWord.raw X capArc compression.expand =
      (compression.blocks.map
          (blockRaw X capArc)).sum -
        (pc1GraphGap X capArc
          compression.trailing).raw := by
  rw [RunCompression.expand,
    PC1GraphWord.raw_append,
    raw_expand_blocks X capArc hcapMid W hq
      compression.blocks compression.trailing
      hallNodup hallOut]
  have htrailingNodup :=
    trailing_nodup hallNodup
  have htrailingOut :=
    trailing_out hallOut
  have hgap :=
    pc1GraphGap_raw
      X capArc hcapMid W hq
      htrailingNodup htrailingOut
  have htrailing :
      PC1GraphWord.raw (p := p) X capArc
          (compression.trailing.map
            (fun a =>
              (RunAtom.exit a :
                PC1GraphWord.Atom p A))) =
        -(pc1GraphGap X capArc
          compression.trailing).raw := by
    simp [PC1GraphWord.raw,
      PC1GraphWord.atomRaw, List.map_map,
      Function.comp_def]
    rw [hgap]
    induction compression.trailing with
    | nil => simp
    | cons a rest ih =>
        simp at ih ⊢
        omega
  rw [htrailing]
  ring

end PC1GraphBlock

end K3.Q1

end Msverify

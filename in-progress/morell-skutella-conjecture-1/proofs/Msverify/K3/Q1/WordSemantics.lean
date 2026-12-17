/-
# WordSemantics.lean — retained ordered words and mass-model conversion

Zero-target entries may be dropped from the retained word because their
nonnegative mass only weakens every upper frame inequality.  Positive
entries and every exit are retained.  `RunCompression` then loses no
retained letter.
-/
import Msverify.K3.Q1.GraphAlgebra
import Msverify.K3.Q1.RunCompression

namespace Msverify.K3.Q1

/-- One S2X exit with its normalized net-mass contribution. -/
structure S2XExitMass (p : Parameters) where
  gap : S2XGap
  net : ℝ
  thirdNet : ℝ
  score_le_net : -gap.adjusted p ≤ net
  raw_pos : 0 < gap.raw

namespace S2XExitMass

def aggregateGap {p : Parameters}
    (exits : List (S2XExitMass p)) : S2XGap where
  thin := (exits.map (fun exit => exit.gap.thin)).sum
  mid := (exits.map (fun exit => exit.gap.mid)).sum

noncomputable def aggregateNet {p : Parameters}
    (exits : List (S2XExitMass p)) : ℝ :=
  (exits.map S2XExitMass.net).sum

theorem aggregateGap_raw {p : Parameters}
    (exits : List (S2XExitMass p)) :
    (aggregateGap exits).raw =
      (exits.map (fun exit => exit.gap.raw)).sum := by
  induction exits with
  | nil => simp [aggregateGap, S2XGap.raw]
  | cons exit rest ih =>
      simp [aggregateGap, S2XGap.raw] at ih ⊢
      omega

theorem aggregateGap_adjusted {p : Parameters}
    (exits : List (S2XExitMass p)) :
    (aggregateGap exits).adjusted p =
      (exits.map (fun exit => exit.gap.adjusted p)).sum := by
  unfold aggregateGap S2XGap.adjusted
  push_cast
  rw [List.sum_map_add]
  simp_rw [List.sum_map_mul_left]
  simp [List.map_map, Function.comp_def]

theorem aggregate_score_le_net {p : Parameters}
    (exits : List (S2XExitMass p)) :
    -(aggregateGap exits).adjusted p ≤ aggregateNet exits := by
  rw [aggregateGap_adjusted]
  unfold aggregateNet
  induction exits with
  | nil => simp
  | cons exit rest ih =>
      simp at ih ⊢
      linarith [exit.score_le_net]

theorem aggregate_raw_pos {p : Parameters}
    {exits : List (S2XExitMass p)} (hne : exits ≠ []) :
    0 < (aggregateGap exits).raw := by
  rw [aggregateGap_raw]
  obtain ⟨first, rest, rfl⟩ :=
    List.exists_cons_of_ne_nil hne
  simp
  have := first.raw_pos
  omega

end S2XExitMass

abbrev S2XRetainedAtom (p : Parameters) :=
  RunAtom (GroupedEntry p) (S2XExitMass p)

namespace S2XRetained

noncomputable def atomNet {p : Parameters} :
    S2XRetainedAtom p → ℝ
  | .entry entry => entry.totalMass
  | .exit exit => exit.net

noncomputable def atomThird {p : Parameters} :
    S2XRetainedAtom p → ℝ
  | .entry entry => entry.mass3
  | .exit exit => exit.thirdNet

def atomRaw {p : Parameters} :
    S2XRetainedAtom p → ℤ
  | .entry entry => entry.kind.target
  | .exit exit => -(exit.gap.raw : ℤ)

noncomputable def net (p : Parameters)
    (word : List (S2XRetainedAtom p)) : ℝ :=
  (word.map atomNet).sum

def raw (p : Parameters)
    (word : List (S2XRetainedAtom p)) : ℤ :=
  (word.map atomRaw).sum

theorem net_append {p : Parameters}
    (left right : List (S2XRetainedAtom p)) :
    net p (left ++ right) = net p left + net p right := by
  simp [net, List.map_append, List.sum_append]

theorem raw_append {p : Parameters}
    (left right : List (S2XRetainedAtom p)) :
    raw p (left ++ right) = raw p left + raw p right := by
  simp [raw, List.map_append, List.sum_append]

noncomputable def blockNet {p : Parameters}
    (block : RunBlock (GroupedEntry p) (S2XExitMass p)) : ℝ :=
  S2XExitMass.aggregateNet block.gap +
    GroupedRun.totalMass block.entries

noncomputable def internalNet {p : Parameters} :
    List (RunBlock (GroupedEntry p) (S2XExitMass p)) → ℝ
  | [] => 0
  | first :: rest =>
      GroupedRun.totalMass first.entries +
        (rest.map blockNet).sum

def blockRaw {p : Parameters}
    (block : RunBlock (GroupedEntry p) (S2XExitMass p)) : ℤ :=
  (block.entries.map
      (fun entry => (entry.kind.target : ℤ))).sum -
    (S2XExitMass.aggregateGap block.gap).raw

theorem net_expand_block {p : Parameters}
    (block : RunBlock (GroupedEntry p) (S2XExitMass p)) :
    net p block.expand = blockNet block := by
  simp [net, RunBlock.expand, atomNet, blockNet,
    S2XExitMass.aggregateNet, GroupedRun.totalMass,
    List.map_map, Function.comp_def, List.sum_append]

theorem raw_expand_block {p : Parameters}
    (block : RunBlock (GroupedEntry p) (S2XExitMass p)) :
    raw p block.expand = blockRaw block := by
  simp [raw, RunBlock.expand, atomRaw, blockRaw,
    List.map_map, Function.comp_def, List.sum_append,
    S2XExitMass.aggregateGap_raw]
  have hneg :
      (block.gap.map (fun x => -(x.gap.raw : ℤ))).sum =
        -(block.gap.map (fun x => (x.gap.raw : ℤ))).sum := by
    induction block.gap with
    | nil => simp
    | cons exit rest ih =>
        simp at ih ⊢
        omega
  rw [hneg]
  ring

theorem net_expand_blocks {p : Parameters}
    (blocks : List
      (RunBlock (GroupedEntry p) (S2XExitMass p))) :
    net p (blocks.flatMap RunBlock.expand) =
      (blocks.map blockNet).sum := by
  induction blocks with
  | nil => simp [net]
  | cons block rest ih =>
      simp only [List.flatMap_cons, List.map_cons, List.sum_cons]
      unfold net
      rw [List.map_append, List.sum_append]
      change
        net p block.expand +
            net p (rest.flatMap RunBlock.expand) =
          blockNet block + (rest.map blockNet).sum
      rw [net_expand_block, ih]

theorem raw_expand_blocks {p : Parameters}
    (blocks : List
      (RunBlock (GroupedEntry p) (S2XExitMass p))) :
    raw p (blocks.flatMap RunBlock.expand) =
      (blocks.map blockRaw).sum := by
  induction blocks with
  | nil => simp [raw]
  | cons block rest ih =>
      simp only [List.flatMap_cons, List.map_cons, List.sum_cons]
      unfold raw
      rw [List.map_append, List.sum_append]
      change
        raw p block.expand +
            raw p (rest.flatMap RunBlock.expand) =
          blockRaw block + (rest.map blockRaw).sum
      rw [raw_expand_block, ih]

theorem net_expand_compression {p : Parameters}
    (compression : RunCompression
      (GroupedEntry p) (S2XExitMass p)) :
    net p compression.expand =
      (compression.blocks.map blockNet).sum +
        S2XExitMass.aggregateNet compression.trailing := by
  rw [RunCompression.expand, net_append]
  rw [net_expand_blocks]
  simp [net, atomNet, S2XExitMass.aggregateNet,
    List.map_map, Function.comp_def]

theorem raw_expand_compression {p : Parameters}
    (compression : RunCompression
      (GroupedEntry p) (S2XExitMass p)) :
    raw p compression.expand =
      (compression.blocks.map blockRaw).sum -
        (S2XExitMass.aggregateGap compression.trailing).raw := by
  rw [RunCompression.expand, raw_append]
  rw [raw_expand_blocks]
  have hneg :
      raw p (compression.trailing.map RunAtom.exit) =
        -((compression.trailing.map
          (fun exit => (exit.gap.raw : ℤ))).sum) := by
    induction compression.trailing with
    | nil => simp [raw]
    | cons exit rest ih =>
        simp [raw, atomRaw] at ih ⊢
        omega
  rw [hneg, S2XExitMass.aggregateGap_raw]
  push_cast
  simp [List.map_map, Function.comp_def]
  ring

theorem net_internal_expand {p : Parameters}
    (first : RunBlock (GroupedEntry p) (S2XExitMass p))
    (rest : List
      (RunBlock (GroupedEntry p) (S2XExitMass p))) :
    net p
        (first.entries.map RunAtom.entry ++
          rest.flatMap RunBlock.expand) =
      internalNet (first :: rest) := by
  rw [net_append]
  change
    net p (first.entries.map RunAtom.entry) +
        net p (rest.flatMap RunBlock.expand) =
      GroupedRun.totalMass first.entries +
        (rest.map blockNet).sum
  have hfirst :
      net p (first.entries.map RunAtom.entry) =
        GroupedRun.totalMass first.entries := by
    simp [net, atomNet, GroupedRun.totalMass,
      List.map_map, Function.comp_def]
  rw [hfirst]
  rw [net_expand_blocks]

noncomputable def blockToMassStep {p : Parameters}
    (block : RunBlock (GroupedEntry p) (S2XExitMass p))
    (hbudget : GroupedRun.thirdMass block.entries ≤ 1) :
    S2XMassStep p where
  gap := S2XExitMass.aggregateGap block.gap
  gapNet := S2XExitMass.aggregateNet block.gap
  gap_score_le_net :=
    S2XExitMass.aggregate_score_le_net block.gap
  entries := block.entries
  entries_ne_nil := block.entries_ne_nil
  group3_budget := hbudget

end S2XRetained

end Msverify.K3.Q1

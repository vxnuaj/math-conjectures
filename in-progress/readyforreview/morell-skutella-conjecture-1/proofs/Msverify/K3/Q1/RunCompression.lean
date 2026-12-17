/-
# RunCompression.lean — lossless maximal-run decomposition

For an ordered word containing positive entries and exits, `compress`
groups consecutive entries into maximal nonempty runs and records every
exit in the gap before the next run (or in the trailing gap).  The
expansion theorem proves that no retained letter is lost.  A separate
theorem proves that every nonfirst run has a nonempty preceding gap.
-/
import Mathlib

namespace Msverify.K3.Q1

inductive RunAtom (Entry Exit : Type*)
  | entry : Entry → RunAtom Entry Exit
  | exit : Exit → RunAtom Entry Exit
  deriving Repr

structure RunBlock (Entry Exit : Type*) where
  gap : List Exit
  entries : List Entry
  entries_ne_nil : entries ≠ []

structure RunCompression (Entry Exit : Type*) where
  blocks : List (RunBlock Entry Exit)
  trailing : List Exit

namespace RunBlock

def expand {Entry Exit : Type*}
    (block : RunBlock Entry Exit) : List (RunAtom Entry Exit) :=
  block.gap.map RunAtom.exit ++
    block.entries.map RunAtom.entry

end RunBlock

namespace RunCompression

def expand {Entry Exit : Type*}
    (compression : RunCompression Entry Exit) :
    List (RunAtom Entry Exit) :=
  compression.blocks.flatMap RunBlock.expand ++
    compression.trailing.map RunAtom.exit

def separated {Entry Exit : Type*}
    (blocks : List (RunBlock Entry Exit)) : Prop :=
  match blocks with
  | [] => True
  | _ :: rest => ∀ block ∈ rest, block.gap ≠ []

end RunCompression

/-- Right-to-left maximal-run compression. -/
def compress {Entry Exit : Type*} :
    List (RunAtom Entry Exit) → RunCompression Entry Exit
  | [] => ⟨[], []⟩
  | RunAtom.exit x :: rest =>
      let result := compress rest
      match result.blocks with
      | [] => ⟨[], x :: result.trailing⟩
      | first :: later =>
          ⟨{ first with gap := x :: first.gap } :: later,
            result.trailing⟩
  | RunAtom.entry e :: rest =>
      let result := compress rest
      match result.blocks with
      | [] =>
          ⟨[⟨[], [e], by simp⟩], result.trailing⟩
      | first :: later =>
          if hgap : first.gap = [] then
            ⟨{ first with
                entries := e :: first.entries
                entries_ne_nil := by simp } :: later,
              result.trailing⟩
          else
            ⟨⟨[], [e], by simp⟩ :: first :: later,
              result.trailing⟩

theorem compress_expand
    {Entry Exit : Type*}
    (word : List (RunAtom Entry Exit)) :
    (compress word).expand = word := by
  induction word with
  | nil => rfl
  | cons atom rest ih =>
      cases atom with
      | exit x =>
          simp only [compress]
          generalize hresult : compress rest = result at ih
          cases hblocks : result.blocks with
          | nil =>
              simp [RunCompression.expand, hblocks,
                RunBlock.expand] at ih ⊢
              exact ih
          | cons first later =>
              simp [RunCompression.expand, RunBlock.expand,
                hblocks] at ih ⊢
              exact ih
      | entry e =>
          simp only [compress]
          generalize hresult : compress rest = result at ih
          cases hblocks : result.blocks with
          | nil =>
              simp [RunCompression.expand, RunBlock.expand,
                hblocks] at ih ⊢
              exact ih
          | cons first later =>
              by_cases hgap : first.gap = []
              · simp [hgap, RunCompression.expand,
                  RunBlock.expand, hblocks] at ih ⊢
                exact ih
              · simp [hgap, RunCompression.expand,
                  RunBlock.expand, hblocks] at ih ⊢
                exact ih

theorem compress_separated
    {Entry Exit : Type*}
    (word : List (RunAtom Entry Exit)) :
    RunCompression.separated (compress word).blocks := by
  induction word with
  | nil => trivial
  | cons atom rest ih =>
      cases atom with
      | exit x =>
          simp only [compress]
          generalize hresult : compress rest = result at ih
          cases hblocks : result.blocks with
          | nil => trivial
          | cons first later =>
              unfold RunCompression.separated at ih ⊢
              simp only [hblocks] at ih
              exact ih
      | entry e =>
          simp only [compress]
          generalize hresult : compress rest = result at ih
          cases hblocks : result.blocks with
          | nil =>
              simp [RunCompression.separated]
          | cons first later =>
              by_cases hgap : first.gap = []
              · simp only [hgap, dite_true]
                unfold RunCompression.separated at ih ⊢
                simp only [hblocks] at ih
                exact ih
              · simp only [hgap, dite_false]
                unfold RunCompression.separated at ih ⊢
                simp only [hblocks] at ih
                intro block hmem
                simp only [List.mem_cons] at hmem
                rcases hmem with rfl | hmem
                · exact hgap
                · exact ih block hmem

theorem separated_of_split
    {Entry Exit : Type*}
    {blocks : List (RunBlock Entry Exit)}
    (hseparated : RunCompression.separated blocks)
    {before : List (RunBlock Entry Exit)}
    {block : RunBlock Entry Exit}
    {after : List (RunBlock Entry Exit)}
    (hsplit : blocks = before ++ block :: after)
    (hbefore : before ≠ []) :
    block.gap ≠ [] := by
  obtain ⟨first, beforeTail, rfl⟩ :=
    List.exists_cons_of_ne_nil hbefore
  unfold RunCompression.separated at hseparated
  rw [hsplit] at hseparated
  simp only [List.cons_append] at hseparated
  apply hseparated block
  simp

theorem expand_block_split
    {Entry Exit : Type*}
    (compression : RunCompression Entry Exit)
    {before after : List (RunBlock Entry Exit)}
    {block : RunBlock Entry Exit}
    (hsplit :
      compression.blocks = before ++ block :: after) :
    compression.expand =
      before.flatMap RunBlock.expand ++
        block.gap.map RunAtom.exit ++
        block.entries.map RunAtom.entry ++
        (after.flatMap RunBlock.expand ++
          compression.trailing.map RunAtom.exit) := by
  rw [RunCompression.expand, hsplit]
  simp [RunBlock.expand, List.flatMap_append,
    List.append_assoc]

theorem expand_blocks_prefix
    {Entry Exit : Type*}
    (compression : RunCompression Entry Exit)
    {front back : List (RunBlock Entry Exit)}
    (hsplit : compression.blocks = front ++ back) :
    compression.expand =
      front.flatMap RunBlock.expand ++
        (back.flatMap RunBlock.expand ++
          compression.trailing.map RunAtom.exit) := by
  rw [RunCompression.expand, hsplit]
  simp [List.flatMap_append, List.append_assoc]

theorem entry_frame_ends_entry
    {Entry Exit : Type*}
    (first : RunBlock Entry Exit)
    (rest : List (RunBlock Entry Exit)) :
    ∃ prior lastEntry,
      first.entries.map RunAtom.entry ++
          rest.flatMap RunBlock.expand =
        prior ++ [RunAtom.entry lastEntry] := by
  let firstNoGap : RunBlock Entry Exit := {
    gap := []
    entries := first.entries
    entries_ne_nil := first.entries_ne_nil }
  let blocks := firstNoGap :: rest
  have hblocks : blocks ≠ [] := by
    simp [blocks]
  let lastBlock := blocks.getLast hblocks
  let priorBlocks := blocks.dropLast
  have hdecomp :
      blocks = priorBlocks ++ [lastBlock] :=
    (List.dropLast_append_getLast hblocks).symm
  let lastEntry :=
    lastBlock.entries.getLast lastBlock.entries_ne_nil
  have hentries :
      lastBlock.entries =
        lastBlock.entries.dropLast ++ [lastEntry] :=
    (List.dropLast_append_getLast
      lastBlock.entries_ne_nil).symm
  refine ⟨priorBlocks.flatMap RunBlock.expand ++
      lastBlock.gap.map RunAtom.exit ++
      lastBlock.entries.dropLast.map RunAtom.entry,
    lastEntry, ?_⟩
  have hexpand :
      blocks.flatMap RunBlock.expand =
        (priorBlocks.flatMap RunBlock.expand ++
            lastBlock.gap.map RunAtom.exit ++
            lastBlock.entries.dropLast.map RunAtom.entry) ++
          [RunAtom.entry lastEntry] := by
    rw [hdecomp]
    simp only [List.flatMap_append,
      List.flatMap_singleton, RunBlock.expand]
    rw [hentries]
    simp [List.map_append, List.append_assoc]
  simpa [blocks, firstNoGap, RunBlock.expand] using hexpand

end Msverify.K3.Q1

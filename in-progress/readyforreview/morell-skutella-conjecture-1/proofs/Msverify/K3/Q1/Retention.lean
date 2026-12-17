/-
# Retention.lean — sound deletion of target-zero entry slots

The exact graph word contains every crossing arc.  Q1's run theorem
retains every exit and every positive-target entry, deleting only
target-zero entries.  This file proves the generic list facts needed for
that one-way relaxation:

* a retained decomposition lifts to a decomposition of the full word;
* deleted letters contribute nonnegative signed mass;
* the last full letter of a piece whose retained image ends in an entry
  is itself an entry.
-/
import Msverify.K3.Q1.OrderedCut

namespace Msverify.K3.Q1

variable {V A Entry Exit : Type*}
variable [Fintype V] [Fintype A]
variable [DecidableEq V] [DecidableEq A]
variable {tail head : A → V}
variable {position : A → ℕ} {S : Finset V}

/-- A retention map on one ordered cut.  `none` is permitted only for
an entering arc; hence every exit is retained. -/
structure CutRetention
    (order : OrderedCut (tail := tail) (head := head) position S)
    (Entry Exit : Type*) where
  select : A → Option (RunAtom Entry Exit)
  selected_entry :
    ∀ {a e}, select a = some (.entry e) →
      a ∈ inCut tail head S
  selected_exit :
    ∀ {a x}, select a = some (.exit x) →
      a ∈ outCut tail head S
  omitted_entry :
    ∀ {a}, a ∈ order.arcs → select a = none →
      a ∈ inCut tail head S

namespace CutRetention

def retained
    {order : OrderedCut (tail := tail) (head := head) position S}
    (retention : CutRetention order Entry Exit) :
    List (RunAtom Entry Exit) :=
  order.arcs.filterMap retention.select

theorem filterMap_sum_le
    {order : OrderedCut (tail := tail) (head := head) position S}
    (retention : CutRetention order Entry Exit)
    (arcValue : A → ℝ)
    (atomValue : RunAtom Entry Exit → ℝ)
    (hselected :
      ∀ {a atom}, retention.select a = some atom →
        atomValue atom = arcValue a)
    (homitted :
      ∀ {a}, a ∈ order.arcs →
        retention.select a = none → 0 ≤ arcValue a)
    (arcs : List A) (hsub : ∀ a ∈ arcs, a ∈ order.arcs) :
    (arcs.filterMap retention.select |>.map atomValue).sum ≤
      (arcs.map arcValue).sum := by
  induction arcs with
  | nil => simp
  | cons a rest ih =>
      have ha : a ∈ order.arcs := hsub a (by simp)
      have hrest : ∀ b ∈ rest, b ∈ order.arcs := by
        intro b hb
        exact hsub b (by simp [hb])
      specialize ih hrest
      cases hselect : retention.select a with
      | none =>
          simp [hselect]
          exact ih.trans (le_add_of_nonneg_left
            (homitted ha hselect))
      | some atom =>
          simp [hselect]
          rw [hselected hselect]
          exact add_le_add (le_refl _) ih

theorem filterMap_sum_eq
    {order : OrderedCut (tail := tail) (head := head) position S}
    (retention : CutRetention order Entry Exit)
    (arcValue : A → ℝ)
    (atomValue : RunAtom Entry Exit → ℝ)
    (hselected :
      ∀ {a atom}, retention.select a = some atom →
        atomValue atom = arcValue a)
    (homitted :
      ∀ {a}, a ∈ order.arcs →
        retention.select a = none → arcValue a = 0)
    (arcs : List A) (hsub : ∀ a ∈ arcs, a ∈ order.arcs) :
    (arcs.filterMap retention.select |>.map atomValue).sum =
      (arcs.map arcValue).sum := by
  induction arcs with
  | nil => simp
  | cons a rest ih =>
      have ha : a ∈ order.arcs := hsub a (by simp)
      have hrest : ∀ b ∈ rest, b ∈ order.arcs := by
        intro b hb
        exact hsub b (by simp [hb])
      specialize ih hrest
      cases hselect : retention.select a with
      | none =>
          simp [hselect, homitted ha hselect, ih]
      | some atom =>
          simp [hselect, hselected hselect, ih]

theorem filterMap_sum_eq_int
    {order : OrderedCut (tail := tail) (head := head) position S}
    (retention : CutRetention order Entry Exit)
    (arcValue : A → ℤ)
    (atomValue : RunAtom Entry Exit → ℤ)
    (hselected :
      ∀ {a atom}, retention.select a = some atom →
        atomValue atom = arcValue a)
    (homitted :
      ∀ {a}, a ∈ order.arcs →
        retention.select a = none → arcValue a = 0)
    (arcs : List A) (hsub : ∀ a ∈ arcs, a ∈ order.arcs) :
    (arcs.filterMap retention.select |>.map atomValue).sum =
      (arcs.map arcValue).sum := by
  induction arcs with
  | nil => simp
  | cons a rest ih =>
      have ha : a ∈ order.arcs := hsub a (by simp)
      have hrest : ∀ b ∈ rest, b ∈ order.arcs := by
        intro b hb
        exact hsub b (by simp [hb])
      specialize ih hrest
      cases hselect : retention.select a with
      | none =>
          simp [hselect, homitted ha hselect, ih]
      | some atom =>
          simp [hselect, hselected hselect, ih]

theorem split_after_selected
    {order : OrderedCut (tail := tail) (head := head) position S}
    (retention : CutRetention order Entry Exit)
    {before after : List (RunAtom Entry Exit)}
    {atom : RunAtom Entry Exit}
    (hsplit :
      retention.retained = before ++ atom :: after) :
    ∃ fullBefore arc fullAfter,
      order.arcs = fullBefore ++ arc :: fullAfter ∧
      retention.select arc = some atom ∧
      fullAfter.filterMap retention.select = after := by
  unfold retained at hsplit
  rw [List.filterMap_eq_append_iff] at hsplit
  obtain ⟨left, right, hfull, hleft, hright⟩ := hsplit
  rw [List.filterMap_eq_cons_iff] at hright
  obtain ⟨skipped, arc, rest, hrightFull, _,
    harc, hrest⟩ := hright
  refine ⟨left ++ skipped, arc, rest, ?_, harc, hrest⟩
  rw [hfull, hrightFull]
  simp [List.append_assoc]

theorem full_piece_of_retained_append
    {order : OrderedCut (tail := tail) (head := head) position S}
    (retention : CutRetention order Entry Exit)
    {left right : List (RunAtom Entry Exit)}
    (hsplit : retention.retained = left ++ right) :
    ∃ fullLeft fullRight,
      order.arcs = fullLeft ++ fullRight ∧
      fullLeft.filterMap retention.select = left ∧
      fullRight.filterMap retention.select = right := by
  unfold retained at hsplit
  exact List.filterMap_eq_append_iff.mp hsplit

theorem last_mem_order
    {order : OrderedCut (tail := tail) (head := head) position S}
    {arcs : List A} (hne : arcs ≠ [])
    (hsub : ∀ a ∈ arcs, a ∈ order.arcs) :
    arcs.getLast hne ∈ order.arcs :=
  hsub _ (List.getLast_mem hne)

theorem last_is_entry_of_image_ends_entry
    {order : OrderedCut (tail := tail) (head := head) position S}
    (retention : CutRetention order Entry Exit)
    {arcs : List A} {prior : List (RunAtom Entry Exit)}
    {entry : Entry}
    (hsub : ∀ a ∈ arcs, a ∈ order.arcs)
    (himage :
      arcs.filterMap retention.select =
        prior ++ [.entry entry]) :
    ∃ hne : arcs ≠ [],
      arcs.getLast hne ∈ inCut tail head S := by
  have hnonemptyImage :
      arcs.filterMap retention.select ≠ [] := by
    rw [himage]
    simp
  have hne : arcs ≠ [] := by
    intro hzero
    subst arcs
    simp at hnonemptyImage
  refine ⟨hne, ?_⟩
  let last := arcs.getLast hne
  have hlastMem : last ∈ order.arcs :=
    last_mem_order hne hsub
  cases hselect : retention.select last with
  | none =>
      exact retention.omitted_entry hlastMem hselect
  | some atom =>
      have hdecomp :
          arcs = arcs.dropLast ++ [last] :=
        (List.dropLast_append_getLast hne).symm
      rw [hdecomp, List.filterMap_append] at himage
      simp [hselect] at himage
      cases atom with
      | entry e =>
          simpa [last] using retention.selected_entry hselect
      | exit x =>
          cases himage.2

theorem piece_sum_le
    {order : OrderedCut (tail := tail) (head := head) position S}
    (retention : CutRetention order Entry Exit)
    (arcValue : A → ℝ)
    (atomValue : RunAtom Entry Exit → ℝ)
    (hselected :
      ∀ {a atom}, retention.select a = some atom →
        atomValue atom = arcValue a)
    (homitted :
      ∀ {a}, a ∈ order.arcs →
        retention.select a = none → 0 ≤ arcValue a)
    {arcs : List A} (hsub : ∀ a ∈ arcs, a ∈ order.arcs) :
    (arcs.filterMap retention.select |>.map atomValue).sum ≤
      (arcs.map arcValue).sum :=
  retention.filterMap_sum_le arcValue atomValue
    hselected homitted arcs hsub

theorem retained_prefix_ending_entry_le
    {order : OrderedCut (tail := tail) (head := head) position S}
    (retention : CutRetention order Entry Exit)
    {s : V} {value : ℝ} {flow : A → ℝ}
    (hvalue : 0 ≤ value)
    (hpre :
      ∀ τ, OrderedPrefixCrossingAt tail head
        s value flow position S τ)
    (atomValue : RunAtom Entry Exit → ℝ)
    (hselected :
      ∀ {a atom}, retention.select a = some atom →
        atomValue atom =
          OrderedCut.signedMass
            (tail := tail) (head := head) flow S a)
    (homitted :
      ∀ {a}, a ∈ order.arcs →
        retention.select a = none →
        0 ≤ OrderedCut.signedMass
          (tail := tail) (head := head) flow S a)
    {prior rest : List (RunAtom Entry Exit)} {entry : Entry}
    (hsplit :
      retention.retained =
        (prior ++ [RunAtom.entry entry]) ++ rest) :
    ((prior ++ [RunAtom.entry entry]).map atomValue).sum ≤ value := by
  obtain ⟨fullPrefix, fullRest, hfull, himage, _⟩ :=
    retention.full_piece_of_retained_append hsplit
  have hsub :
      ∀ a ∈ fullPrefix, a ∈ order.arcs := by
    intro a ha
    rw [hfull]
    simp [ha]
  obtain ⟨hne, hlastEntry⟩ :=
    retention.last_is_entry_of_image_ends_entry hsub himage
  let last := fullPrefix.getLast hne
  have hprefixDecomp :
      fullPrefix = fullPrefix.dropLast ++ [last] := by
    exact (List.dropLast_append_getLast hne).symm
  have horderDecomp :
      order.arcs =
        fullPrefix.dropLast ++ last :: fullRest := by
    rw [hfull, hprefixDecomp]
    simp [List.append_assoc]
  have hfullBound :=
    order.signed_prefix_to_entry_le hvalue hpre
      horderDecomp (by simpa [last] using hlastEntry)
  have hretainBound :=
    retention.piece_sum_le
      (OrderedCut.signedMass
        (tail := tail) (head := head) flow S)
      atomValue hselected homitted hsub
  rw [himage] at hretainBound
  rw [hprefixDecomp] at hretainBound
  simpa [OrderedCut.signedSum] using
    hretainBound.trans hfullBound

theorem retained_prefix_ending_entry_le_exact
    {order : OrderedCut (tail := tail) (head := head) position S}
    (retention : CutRetention order Entry Exit)
    {s : V} {value : ℝ} {flow : A → ℝ}
    (hpre :
      ∀ τ, OrderedPrefixCrossingAt tail head
        s value flow position S τ)
    (atomValue : RunAtom Entry Exit → ℝ)
    (hselected :
      ∀ {a atom}, retention.select a = some atom →
        atomValue atom =
          OrderedCut.signedMass
            (tail := tail) (head := head) flow S a)
    (homitted :
      ∀ {a}, a ∈ order.arcs →
        retention.select a = none →
        0 ≤ OrderedCut.signedMass
          (tail := tail) (head := head) flow S a)
    {prior rest : List (RunAtom Entry Exit)} {entry : Entry}
    (hsplit :
      retention.retained =
        (prior ++ [RunAtom.entry entry]) ++ rest) :
    ((prior ++ [RunAtom.entry entry]).map atomValue).sum ≤
      if s ∈ S then 0 else value := by
  obtain ⟨fullPrefix, fullRest, hfull, himage, _⟩ :=
    retention.full_piece_of_retained_append hsplit
  have hsub :
      ∀ a ∈ fullPrefix, a ∈ order.arcs := by
    intro a ha
    rw [hfull]
    simp [ha]
  obtain ⟨hne, hlastEntry⟩ :=
    retention.last_is_entry_of_image_ends_entry hsub himage
  let last := fullPrefix.getLast hne
  have hprefixDecomp :
      fullPrefix = fullPrefix.dropLast ++ [last] := by
    exact (List.dropLast_append_getLast hne).symm
  have horderDecomp :
      order.arcs =
        fullPrefix.dropLast ++ last :: fullRest := by
    rw [hfull, hprefixDecomp]
    simp [List.append_assoc]
  have hfullBound :=
    order.signed_prefix_entry_le hpre
      horderDecomp (by simpa [last] using hlastEntry)
  have hretainBound :=
    retention.piece_sum_le
      (OrderedCut.signedMass
        (tail := tail) (head := head) flow S)
      atomValue hselected homitted hsub
  rw [himage] at hretainBound
  rw [hprefixDecomp] at hretainBound
  simpa [OrderedCut.signedSum] using
    hretainBound.trans hfullBound

theorem retained_internal_exit_to_entry_le
    {order : OrderedCut (tail := tail) (head := head) position S}
    (retention : CutRetention order Entry Exit)
    {s : V} {value : ℝ} {flow : A → ℝ}
    (hpre :
      ∀ τ, OrderedPrefixCrossingAt tail head
        s value flow position S τ)
    (atomValue : RunAtom Entry Exit → ℝ)
    (hselected :
      ∀ {a atom}, retention.select a = some atom →
        atomValue atom =
          OrderedCut.signedMass
            (tail := tail) (head := head) flow S a)
    (homitted :
      ∀ {a}, a ∈ order.arcs →
        retention.select a = none →
        0 ≤ OrderedCut.signedMass
          (tail := tail) (head := head) flow S a)
    {before segment after : List (RunAtom Entry Exit)}
    {exit : Exit} {prior : List (RunAtom Entry Exit)}
    {entry : Entry}
    (hword :
      retention.retained =
        before ++ RunAtom.exit exit :: segment ++ after)
    (hsegment : segment = prior ++ [RunAtom.entry entry]) :
    (segment.map atomValue).sum ≤ value := by
  have hword' :
      retention.retained =
        before ++ RunAtom.exit exit :: (segment ++ after) := by
    simpa [List.append_assoc] using hword
  obtain ⟨fullBefore, exitArc, fullRest,
      hfull, hselectExit, hrestImage⟩ :=
    retention.split_after_selected hword'
  have hexit :
      exitArc ∈ outCut tail head S :=
    retention.selected_exit hselectExit
  have hrestSplit :
      fullRest.filterMap retention.select =
        segment ++ after := hrestImage
  rw [List.filterMap_eq_append_iff] at hrestSplit
  obtain ⟨fullSegment, fullAfter, hrestFull,
      hsegmentImage, _⟩ := hrestSplit
  have horder :
      order.arcs =
        fullBefore ++ exitArc :: fullSegment ++ fullAfter := by
    rw [hfull, hrestFull]
    simp [List.append_assoc]
  have hsub :
      ∀ a ∈ fullSegment, a ∈ order.arcs := by
    intro a ha
    rw [horder]
    simp [ha]
  have hsegmentEnds :
      fullSegment.filterMap retention.select =
        prior ++ [RunAtom.entry entry] := by
    rw [hsegmentImage, hsegment]
  obtain ⟨hne, hlastEntry⟩ :=
    retention.last_is_entry_of_image_ends_entry
      hsub hsegmentEnds
  let last := fullSegment.getLast hne
  have hsegmentDecomp :
      fullSegment = fullSegment.dropLast ++ [last] :=
    (List.dropLast_append_getLast hne).symm
  have horderDecomp :
      order.arcs =
        fullBefore ++ exitArc ::
          fullSegment.dropLast ++ last :: fullAfter := by
    rw [horder, hsegmentDecomp]
    simp [List.append_assoc]
  have hfullBound :=
    order.signed_interval_exit_to_entry_le hpre
      horderDecomp hexit
      (by simpa [last] using hlastEntry)
  have hretainBound :=
    retention.piece_sum_le
      (OrderedCut.signedMass
        (tail := tail) (head := head) flow S)
      atomValue hselected homitted hsub
  rw [hsegmentImage] at hretainBound
  rw [hsegmentDecomp] at hretainBound
  simpa [OrderedCut.signedSum] using
    hretainBound.trans hfullBound

theorem retained_entry_run_le
    {order : OrderedCut (tail := tail) (head := head) position S}
    (retention : CutRetention order Entry Exit)
    {s : V} {value : ℝ} {flow : A → ℝ}
    (hvalue : 0 ≤ value)
    (hpre :
      ∀ τ, OrderedPrefixCrossingAt tail head
        s value flow position S τ)
    (atomValue : RunAtom Entry Exit → ℝ)
    (hselected :
      ∀ {a atom}, retention.select a = some atom →
        atomValue atom =
          OrderedCut.signedMass
            (tail := tail) (head := head) flow S a)
    (homitted :
      ∀ {a}, a ∈ order.arcs →
        retention.select a = none →
        0 ≤ OrderedCut.signedMass
          (tail := tail) (head := head) flow S a)
    {before : List (RunAtom Entry Exit)}
    {gap : List Exit} {entries : List Entry}
    {after : List (RunAtom Entry Exit)}
    (hword :
      retention.retained =
        before ++ gap.map RunAtom.exit ++
          entries.map RunAtom.entry ++ after)
    (hentries : entries ≠ [])
    (hposition :
      (before = [] ∧ gap = []) ∨ gap ≠ []) :
    ((entries.map RunAtom.entry).map atomValue).sum ≤ value := by
  let lastEntry := entries.getLast hentries
  have hentriesDecomp :
      entries = entries.dropLast ++ [lastEntry] :=
    (List.dropLast_append_getLast hentries).symm
  rcases hposition with ⟨hbefore, hgap⟩ | hgap
  · subst before
    subst gap
    have hprefix :
        retention.retained =
          ((entries.dropLast.map RunAtom.entry) ++
            [RunAtom.entry lastEntry]) ++ after := by
      rw [hentriesDecomp] at hword
      simpa [List.map_append, List.append_assoc] using hword
    have hbound :=
      retention.retained_prefix_ending_entry_le
        hvalue hpre atomValue hselected homitted hprefix
    have hentryMap :
        entries.map
            (fun e => (RunAtom.entry e :
              RunAtom Entry Exit)) =
          entries.dropLast.map
              (fun e => (RunAtom.entry e :
                RunAtom Entry Exit)) ++
            [(RunAtom.entry lastEntry :
              RunAtom Entry Exit)] := by
      rw [hentriesDecomp]
      simp [List.map_append]
    rw [hentryMap]
    exact hbound
  · let lastExit := gap.getLast hgap
    have hgapDecomp :
        gap = gap.dropLast ++ [lastExit] :=
      (List.dropLast_append_getLast hgap).symm
    have hrun :
        retention.retained =
          (before ++ gap.dropLast.map RunAtom.exit) ++
            RunAtom.exit lastExit ::
              entries.map RunAtom.entry ++ after := by
      rw [hgapDecomp] at hword
      simpa [List.map_append, List.append_assoc] using hword
    have hsegment :
        entries.map
            (fun e => (RunAtom.entry e :
              RunAtom Entry Exit)) =
          entries.dropLast.map
              (fun e => (RunAtom.entry e :
                RunAtom Entry Exit)) ++
            [(RunAtom.entry lastEntry :
              RunAtom Entry Exit)] := by
      rw [hentriesDecomp]
      simp [List.map_append]
    exact retention.retained_internal_exit_to_entry_le
      hpre atomValue hselected homitted hrun hsegment

theorem retained_frame_ending_entry_le
    {order : OrderedCut (tail := tail) (head := head) position S}
    (retention : CutRetention order Entry Exit)
    {s : V} {value : ℝ} {flow : A → ℝ}
    (hvalue : 0 ≤ value)
    (hpre :
      ∀ τ, OrderedPrefixCrossingAt tail head
        s value flow position S τ)
    (atomValue : RunAtom Entry Exit → ℝ)
    (hselected :
      ∀ {a atom}, retention.select a = some atom →
        atomValue atom =
          OrderedCut.signedMass
            (tail := tail) (head := head) flow S a)
    (homitted :
      ∀ {a}, a ∈ order.arcs →
        retention.select a = none →
        0 ≤ OrderedCut.signedMass
          (tail := tail) (head := head) flow S a)
    {before : List (RunAtom Entry Exit)}
    {gap : List Exit}
    {framePrior after : List (RunAtom Entry Exit)}
    {lastEntry : Entry}
    (hword :
      retention.retained =
        before ++ gap.map RunAtom.exit ++
          (framePrior ++ [RunAtom.entry lastEntry]) ++ after)
    (hposition :
      (before = [] ∧ gap = []) ∨ gap ≠ []) :
    ((framePrior ++ [RunAtom.entry lastEntry]).map atomValue).sum ≤
      value := by
  rcases hposition with ⟨hbefore, hgap⟩ | hgap
  · subst before
    subst gap
    have hprefix :
        retention.retained =
          (framePrior ++ [RunAtom.entry lastEntry]) ++ after := by
      simpa [List.append_assoc] using hword
    exact retention.retained_prefix_ending_entry_le
      hvalue hpre atomValue hselected homitted hprefix
  · let lastExit := gap.getLast hgap
    have hgapDecomp :
        gap = gap.dropLast ++ [lastExit] :=
      (List.dropLast_append_getLast hgap).symm
    have hframe :
        retention.retained =
          (before ++ gap.dropLast.map RunAtom.exit) ++
            RunAtom.exit lastExit ::
              (framePrior ++ [RunAtom.entry lastEntry]) ++ after := by
      rw [hgapDecomp] at hword
      simpa [List.map_append, List.append_assoc] using hword
    exact retention.retained_internal_exit_to_entry_le
      hpre atomValue hselected homitted hframe rfl

theorem retained_suffix_after_exit_le
    {order : OrderedCut (tail := tail) (head := head) position S}
    (retention : CutRetention order Entry Exit)
    {s : V} {value terminalMass : ℝ} {flow : A → ℝ}
    (hpre :
      ∀ τ, OrderedPrefixCrossingAt tail head
        s value flow position S τ)
    (hglobal :
      OrderedCut.signedSum
          (tail := tail) (head := head)
          flow S order.arcs =
        terminalMass - if s ∈ S then value else 0)
    (atomValue : RunAtom Entry Exit → ℝ)
    (hselected :
      ∀ {a atom}, retention.select a = some atom →
        atomValue atom =
          OrderedCut.signedMass
            (tail := tail) (head := head) flow S a)
    (homitted :
      ∀ {a}, a ∈ order.arcs →
        retention.select a = none →
        0 ≤ OrderedCut.signedMass
          (tail := tail) (head := head) flow S a)
    {before after : List (RunAtom Entry Exit)}
    {exit : Exit}
    (hword :
      retention.retained =
        before ++ RunAtom.exit exit :: after) :
    (after.map atomValue).sum ≤ terminalMass := by
  obtain ⟨fullBefore, exitArc, fullAfter,
      hfull, hselectExit, hafterImage⟩ :=
    retention.split_after_selected hword
  have hexit :
      exitArc ∈ outCut tail head S :=
    retention.selected_exit hselectExit
  have hsub :
      ∀ a ∈ fullAfter, a ∈ order.arcs := by
    intro a ha
    rw [hfull]
    simp [ha]
  have hfullBound :=
    order.signed_suffix_after_exit_le hpre hglobal
      hfull hexit
  have hretainBound :=
    retention.piece_sum_le
      (OrderedCut.signedMass
        (tail := tail) (head := head) flow S)
      atomValue hselected homitted hsub
  rw [hafterImage] at hretainBound
  simpa [OrderedCut.signedSum] using
    hretainBound.trans hfullBound

theorem retained_global_le
    {order : OrderedCut (tail := tail) (head := head) position S}
    (retention : CutRetention order Entry Exit)
    {globalMass : ℝ} {flow : A → ℝ}
    (hglobal :
      OrderedCut.signedSum
          (tail := tail) (head := head)
          flow S order.arcs = globalMass)
    (atomValue : RunAtom Entry Exit → ℝ)
    (hselected :
      ∀ {a atom}, retention.select a = some atom →
        atomValue atom =
          OrderedCut.signedMass
            (tail := tail) (head := head) flow S a)
    (homitted :
      ∀ {a}, a ∈ order.arcs →
        retention.select a = none →
        0 ≤ OrderedCut.signedMass
          (tail := tail) (head := head) flow S a) :
    (retention.retained.map atomValue).sum ≤ globalMass := by
  have hsub :
      ∀ a ∈ order.arcs, a ∈ order.arcs :=
    fun _ ha => ha
  have hretainBound :=
    retention.piece_sum_le
      (OrderedCut.signedMass
        (tail := tail) (head := head) flow S)
      atomValue hselected homitted hsub
  change (retention.retained.map atomValue).sum ≤ _ at hretainBound
  change
    (order.arcs.map
      (OrderedCut.signedMass
        (tail := tail) (head := head) flow S)).sum =
      globalMass at hglobal
  exact hretainBound.trans_eq hglobal

end CutRetention

end Msverify.K3.Q1

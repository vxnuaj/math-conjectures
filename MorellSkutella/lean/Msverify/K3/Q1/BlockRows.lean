/-
Ordinary and open combinations for aligned blocks of arbitrary length.
-/
import Msverify.K3.Q1.FrameRows

namespace Msverify.K3.Q1.Word
noncomputable section

abbrev Entries (A : Type*) := List (A × EntryKind)
abbrev Exits (A : Type*) := List (A × ExitKind)
abbrev Block (A : Type*) := RunBlock (A × EntryKind) (A × ExitKind)
abbrev Compression (A : Type*) := RunCompression (A × EntryKind) (A × ExitKind)

variable {A : Type*}

def ent (l : Entries A) : List (Atom A) := l.map RunAtom.entry
def extGap (l : Exits A) : List (Atom A) := l.map RunAtom.exit

def run (l : Entries A) : RunCounts :=
  ⟨(l.map Prod.snd).count .a1, (l.map Prod.snd).count .a2,
    (l.map Prod.snd).count .a3, (l.map Prod.snd).count .b1, (l.map Prod.snd).count .b2⟩

theorem target_cons (a : A) (k : EntryKind) (l : Entries A) :
    (run ((a,k)::l)).target = k.target + (run l).target := by
  cases k <;> simp [run, RunCounts.target, EntryKind.target] <;> omega

theorem base_cons (p : Parameters) (a : A) (k : EntryKind) (l : Entries A) :
    (run ((a,k)::l)).baseScore p = k.baseContribution p + (run l).baseScore p := by
  simp only [RunCounts.baseScore, target_cons]
  cases k <;> simp [run, RunCounts.anchors, RunCounts.targetTwoFerries,
    EntryKind.baseContribution, EntryKind.isAnchor, EntryKind.isTargetTwoFerry] <;> ring

theorem open_cons (p : Parameters) (a : A) (k : EntryKind) (l : Entries A) :
    (run ((a,k)::l)).openScore p =
      k.baseContribution p + p.beta * k.featureContribution p + (run l).openScore p := by
  simp only [RunCounts.openScore, base_cons]
  cases k <;> simp [run, RunCounts.feature, RunCounts.ferries,
    RunCounts.targetThreeAnchors, EntryKind.featureContribution, EntryKind.isFerry,
    EntryKind.isTargetThreeAnchor] <;> ring

theorem target_pos (b : Block A) : 0 < (run b.entries).target := by
  obtain ⟨⟨a,k⟩,l,h⟩ := List.exists_cons_of_ne_nil b.entries_ne_nil
  rw [h,target_cons]
  cases k <;> simp [EntryKind.target]

def ordinaryCost (p : Parameters) (pc : Bool) (l : Exits A) :=
  (l.map (fun e => e.2.cost p pc)).sum

def threadCost (p : Parameters) (pc : Bool) (l : Exits A) :=
  (l.map (fun e => e.2.cost p pc + p.beta * e.2.thirdCap)).sum

def part (l : List (Block A)) := l.flatMap RunBlock.expand

def segment : List (Block A) → List (Atom A)
  | [] => []
  | b :: l => ent b.entries ++ part l

def increment (p : Parameters) (pc : Bool) (b : Block A) : ℝ :=
  (run b.entries).ordinaryScore p - ordinaryCost p pc b.gap

def openedInc (p : Parameters) (pc : Bool) (b : Block A) : ℝ :=
  (run b.entries).openScore p - threadCost p pc b.gap

def internalScore (p : Parameters) (pc : Bool) : List (Block A) → ℝ
  | [] => 0
  | b :: l => (run b.entries).ordinaryScore p + (l.map (increment p pc)).sum

@[simp] theorem part_append (l r : List (Block A)) :
    part (l ++ r) = part l ++ part r := List.flatMap_append

theorem part_cons (b : Block A) (l : List (Block A)) :
    part (b::l) = extGap b.gap ++ ent b.entries ++ part l := rfl

namespace Shape

variable {w : Shape A} {l r : List (Atom A)}

theorem in_left (h : ListInfix (l ++ r) w.retained) : ListInfix l w.retained := by
  obtain ⟨u,v,h⟩ := h
  exact ⟨u, r ++ v, by simp [h, List.append_assoc]⟩

theorem in_right (h : ListInfix (l ++ r) w.retained) : ListInfix r w.retained := by
  obtain ⟨u,v,h⟩ := h
  exact ⟨u ++ l, v, by simp [h, List.append_assoc]⟩

theorem in_slot {a : Atom A} (h : ListInfix [a] w.retained) : .inr a ∈ w.word := by
  obtain ⟨u,v,h⟩ := h
  have ha : a ∈ w.retained := by simp [h]
  obtain ⟨t,ht,hs⟩ := List.mem_filterMap.mp ha
  cases t with
  | inl _ => cases hs
  | inr _ =>
    simp only [keep, Option.some.injEq] at hs
    subst a
    exact ht

theorem entry_rows {e : Entries A} (h : ListInfix (ent e) w.retained) :
    w.Ordinary (ent e) (run e |>.baseScore w.p) ∧
      w.Opened (ent e) (run e |>.openScore w.p) := by
  induction e with
  | nil =>
    simpa [ent, run, RunCounts.openScore, RunCounts.baseScore, RunCounts.target,
      RunCounts.anchors, RunCounts.targetTwoFerries, RunCounts.feature,
      RunCounts.ferries, RunCounts.targetThreeAnchors] using
      And.intro (Ordinary.empty w) (Opened.empty w)
  | cons head l ih =>
    obtain ⟨a,k⟩ := head
    have he : ent ((a,k)::l) = [.entry (a,k)] ++ ent l := rfl
    rw [he] at h
    have ht := in_slot (in_left h)
    have hb : w.Ordinary [.entry (a,k)] (k.baseContribution w.p) := by
      simpa [Ordinary, total, mass, net, signed] using base_row ht
    have ho : w.Opened [.entry (a,k)]
        (k.baseContribution w.p + w.p.beta * k.featureContribution w.p) := by
      simpa [Opened, total, mass, net, signed] using open_row ht
    have ⟨ib,io⟩ := ih (in_right h)
    rw [he, base_cons, open_cons]
    exact ⟨hb.add ib, ho.add io⟩

theorem ordinary_run {e : Entries A} (h : ListInfix (ent e) w.retained) :
    w.Ordinary (ent e) ((run e).ordinaryScore w.p) := by
  have ⟨hb,ho⟩ := entry_rows h
  unfold RunCounts.ordinaryScore
  by_cases hp : 0 ≤ (run e).feature w.p - 1
  · rw [max_eq_left hp]
    convert ho.close h using 1
    unfold RunCounts.openScore
    ring
  · simpa [max_eq_right (le_of_not_ge hp)] using hb

theorem exit_rows {e : Exits A} (h : ListInfix (extGap e) w.retained) :
    w.Ordinary (extGap e) (-ordinaryCost w.p w.pc e) ∧
      w.Opened (extGap e) (-threadCost w.p w.pc e) := by
  induction e with
  | nil =>
    simpa [extGap, ordinaryCost, threadCost] using
      And.intro (Ordinary.empty w) (Opened.empty w)
  | cons head l ih =>
    obtain ⟨a,k⟩ := head
    have he : extGap ((a,k)::l) = [.exit (a,k)] ++ extGap l := rfl
    rw [he] at h
    have ht := in_slot (in_left h)
    have hb : w.Ordinary [.exit (a,k)] (-(k.cost w.p w.pc)) := by
      apply (Mix.single (.exit ht)).congr
      intro y
      simp [total, mass, net, signed]
      ring
    have ho : w.Opened [.exit (a,k)] (-(k.cost w.p w.pc + w.p.beta * k.thirdCap)) := by
      apply (open_exit ht).congr
      intro y
      simp [total, mass, net, signed]
      ring
    have ⟨ib,io⟩ := ih (in_right h)
    rw [he]
    constructor
    · convert hb.add ib using 1
      simp only [ordinaryCost, List.map_cons, List.sum_cons]
      ring
    · convert ho.add io using 1
      simp only [threadCost, List.map_cons, List.sum_cons]
      ring

theorem part_rows {l : List (Block A)} (h : ListInfix (part l) w.retained) :
    w.Ordinary (part l) (l.map (increment w.p w.pc)).sum ∧
      w.Opened (part l) (l.map (openedInc w.p w.pc)).sum := by
  induction l with
  | nil => exact ⟨Ordinary.empty w, Opened.empty w⟩
  | cons b l ih =>
    rw [part_cons] at *
    have ⟨ob,ot⟩ := exit_rows (in_left (in_left h))
    have he := in_right (in_left h)
    have ⟨ib,io⟩ := ih (in_right h)
    constructor
    · convert (ob.add (ordinary_run he)).add ib using 1
      simp only [List.map_cons, List.sum_cons, increment]
      ring
    · convert (ot.add (entry_rows he).2).add io using 1
      simp only [List.map_cons, List.sum_cons, openedInc]
      ring

theorem segment_rows {l : List (Block A)} (h : ListInfix (segment l) w.retained) :
    w.Ordinary (segment l) (internalScore w.p w.pc l) := by
  cases l with
  | nil => exact Ordinary.empty w
  | cons b l =>
    rw [segment] at h
    exact (ordinary_run (in_left h)).add (part_rows (in_right h)).1

end Shape
end
end Msverify.K3.Q1.Word

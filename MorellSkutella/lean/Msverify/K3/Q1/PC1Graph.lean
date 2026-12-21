/-
# PC1Graph.lean — the literal graph alphabet for PC1(d)

PC1(d) has one distinguished outgoing arc.  Exit letters retain their
original graph arc, so uniqueness of the distinguished letter is derived
from the nodup ordered cut rather than postulated.  Zero-target entries
are deleted exactly as in S2X; every exit is retained.
-/
import Msverify.K3.Q1.S2XGraph
import Msverify.K3.Q1.PC1FrameSemantics

namespace Msverify

open K3Instance K3FractionalFlow

variable {V A : Type*} [Fintype V] [Fintype A]
variable [DecidableEq V] [DecidableEq A]
variable {tail head : A → V}
variable {I : K3Instance tail head}

namespace K3.Q1

/-- A PC1 gap extracted from a list of literal exit arcs.  The
distinguished arc is not counted as an ordinary mid exit. -/
noncomputable def pc1GraphGap
    (X : K3FractionalFlow tail head I) (capArc : A)
    (arcs : List A) : PC1Gap := by
  classical
  exact {
    thin :=
      (arcs.filter fun a => a ≠ capArc ∧ X.Thin a).length
    mid :=
      (arcs.filter fun a => a ≠ capArc ∧ ¬X.Thin a).length
    star := decide (capArc ∈ arcs) }

@[simp] theorem pc1GraphGap_star
    (X : K3FractionalFlow tail head I) (capArc : A)
    (arcs : List A) :
    (pc1GraphGap X capArc arcs).star =
      decide (capArc ∈ arcs) := by
  simp [pc1GraphGap]

/-- Pointwise ordinary-frame cost of a finite PC1 exit. -/
noncomputable def pc1ArcOrdinaryCost
    (p : Parameters) (X : K3FractionalFlow tail head I)
    (capArc a : A) : ℝ := by
  classical
  exact if a = capArc then 1 + p.beta
    else if X.Thin a then 1 else 1 + p.beta

/-- Pointwise open-thread cost.  Every non-designated exit pays the
additional group-3 repair charge `β`. -/
noncomputable def pc1ArcOpenCost
    (p : Parameters) (X : K3FractionalFlow tail head I)
    (capArc a : A) : ℝ := by
  classical
  exact if a = capArc then 1 + p.beta
    else if X.Thin a then 1 + p.beta else 1 + 2 * p.beta

theorem pc1GraphGap_ordinaryCost
    (p : Parameters) (X : K3FractionalFlow tail head I)
    (capArc : A) {arcs : List A} (hnodup : arcs.Nodup) :
    (pc1GraphGap X capArc arcs).ordinaryCost p =
      (arcs.map (pc1ArcOrdinaryCost p X capArc)).sum := by
  induction arcs with
  | nil =>
      simp [pc1GraphGap, PC1Gap.ordinaryCost]
  | cons a rest ih =>
      have hnotmem : a ∉ rest :=
        (List.nodup_cons.mp hnodup).1
      have hrest : rest.Nodup :=
        (List.nodup_cons.mp hnodup).2
      specialize ih hrest
      by_cases hcap : a = capArc
      · subst a
        have hcapRest : capArc ∉ rest := hnotmem
        simp [pc1GraphGap, PC1Gap.ordinaryCost,
          pc1ArcOrdinaryCost, hcapRest] at ih ⊢
        linarith
      · by_cases hthin : X.Thin a
        · simp [pc1GraphGap, PC1Gap.ordinaryCost,
            pc1ArcOrdinaryCost, hcap, Ne.symm hcap,
            hthin] at ih ⊢
          linarith
        · simp [pc1GraphGap, PC1Gap.ordinaryCost,
            pc1ArcOrdinaryCost, hcap, Ne.symm hcap,
            hthin] at ih ⊢
          linarith

theorem pc1GraphGap_openCost
    (p : Parameters) (X : K3FractionalFlow tail head I)
    (capArc : A) {arcs : List A} (hnodup : arcs.Nodup) :
    (pc1GraphGap X capArc arcs).openCost p =
      (arcs.map (pc1ArcOpenCost p X capArc)).sum := by
  induction arcs with
  | nil =>
      simp [pc1GraphGap, PC1Gap.openCost,
        PC1Gap.ordinaryCost]
  | cons a rest ih =>
      have hnotmem : a ∉ rest :=
        (List.nodup_cons.mp hnodup).1
      have hrest : rest.Nodup :=
        (List.nodup_cons.mp hnodup).2
      specialize ih hrest
      by_cases hcap : a = capArc
      · subst a
        have hcapRest : capArc ∉ rest := hnotmem
        simp [pc1GraphGap, PC1Gap.openCost,
          PC1Gap.ordinaryCost, pc1ArcOpenCost,
          hcapRest] at ih ⊢
        linarith
      · by_cases hthin : X.Thin a
        · simp [pc1GraphGap, PC1Gap.openCost,
            PC1Gap.ordinaryCost, pc1ArcOpenCost,
            hcap, Ne.symm hcap, hthin] at ih ⊢
          linarith
        · simp [pc1GraphGap, PC1Gap.openCost,
            PC1Gap.ordinaryCost, pc1ArcOpenCost,
            hcap, Ne.symm hcap, hthin] at ih ⊢
          linarith

theorem pc1GraphGap_raw
    (X : K3FractionalFlow tail head I)
    (capArc : A) (hcapMid : X.Mid capArc)
    (W : PC1CutWitness X capArc)
    (hq : I.q = 1)
    {arcs : List A} (hnodup : arcs.Nodup)
    (hout : ∀ a ∈ arcs, a ∈ outCut tail head W.set) :
    (pc1GraphGap X capArc arcs).raw =
      (arcs.map fun a => (pc1Upper X capArc a).getD 0).sum := by
  induction arcs with
  | nil =>
      simp [pc1GraphGap, PC1Gap.raw]
  | cons a rest ih =>
      have hnotmem : a ∉ rest :=
        (List.nodup_cons.mp hnodup).1
      have hrest : rest.Nodup :=
        (List.nodup_cons.mp hnodup).2
      have haout : a ∈ outCut tail head W.set :=
        hout a (by simp)
      have hrestout :
          ∀ b ∈ rest, b ∈ outCut tail head W.set := by
        intro b hb
        exact hout b (by simp [hb])
      specialize ih hrest hrestout
      by_cases hcap : a = capArc
      · subst a
        have hcapRest : capArc ∉ rest := hnotmem
        simp [pc1GraphGap, PC1Gap.raw, pc1Upper,
          hcapRest] at ih ⊢
        omega
      · have hclass :=
          W.exit_thin_or_mid X capArc hcapMid a haout
        by_cases hthin : X.Thin a
        · simp [pc1GraphGap, PC1Gap.raw, pc1Upper,
            simultaneousCapUpper, hcap, Ne.symm hcap,
            hthin, hq] at ih ⊢
          omega
        · have hmid : X.Mid a := hclass.resolve_left hthin
          simp [pc1GraphGap, PC1Gap.raw, pc1Upper,
            simultaneousCapUpper, hcap, Ne.symm hcap,
            hthin, hmid, hq] at ih ⊢
          omega

/-- Normalized total mass on a finite PC1 exit is strictly below its
ordinary adjusted cost. -/
theorem q1TotalMass_lt_pc1ArcOrdinaryCost
    (X : K3FractionalFlow tail head I)
    (hm : I.m = 1) (hq : I.q = 1)
    (hopen : I.OpenRegime)
    (capArc : A) (hcapMid : X.Mid capArc)
    (W : PC1CutWitness X capArc)
    {a : A} (ha : a ∈ outCut tail head W.set) :
    X.q1TotalMass a <
      pc1ArcOrdinaryCost
        (I.q1Parameters hm hq hopen) X capArc a := by
  have hc : 0 < I.c := I.e2_pos
  by_cases hcap : a = capArc
  · subst a
    have hload : X.aggregate capArc < I.c + I.rho2 := by
      rw [← I.d2_eq_c_add_rho2]
      exact hcapMid.2
    have hscale :
        (1 + I.rho2 / I.c) * I.c =
          I.c + I.rho2 := by
      field_simp [ne_of_gt hc]
    have hnormalized :
        X.aggregate capArc / I.c <
          1 + I.rho2 / I.c := by
      apply (div_lt_iff₀ hc).2
      rw [hscale]
      exact hload
    simpa [K3FractionalFlow.q1TotalMass,
      pc1ArcOrdinaryCost] using hnormalized
  · have hclass :=
      W.exit_thin_or_mid X capArc hcapMid a ha
    by_cases hthin : X.Thin a
    · have hload : X.aggregate a < I.c := by
        unfold K3FractionalFlow.Thin at hthin
        rw [← I.c_eq_d3_of_m_eq_one hm] at hthin
        exact hthin
      have hnormalized : X.aggregate a / I.c < 1 :=
        (div_lt_one hc).2 hload
      simpa [K3FractionalFlow.q1TotalMass,
        pc1ArcOrdinaryCost, hcap, hthin] using hnormalized
    · have hmid : X.Mid a := hclass.resolve_left hthin
      have hload : X.aggregate a < I.c + I.rho2 := by
        rw [← I.d2_eq_c_add_rho2]
        exact hmid.2
      have hscale :
          (1 + I.rho2 / I.c) * I.c =
            I.c + I.rho2 := by
        field_simp [ne_of_gt hc]
      have hnormalized :
          X.aggregate a / I.c <
            1 + I.rho2 / I.c := by
        apply (div_lt_iff₀ hc).2
        rw [hscale]
        exact hload
      simpa [K3FractionalFlow.q1TotalMass,
        pc1ArcOrdinaryCost, hcap, hthin] using hnormalized

/-- The designated exit carries no third commodity when its head is in
the third-terminal-unreachable region. -/
theorem pc1_capArc_third_zero
    (X : K3FractionalFlow tail head I)
    (hdec : ∀ i,
      PathDecomposition tail head I.source (I.terminal i)
        (I.demand i) (X.commodity i))
    (capArc : A)
    (hhead :
      head capArc ∈
        unreachableRegion
          (tail := tail) (head := head) (I.terminal 2)) :
    X.commodity 2 capArc = 0 := by
  exact flow_zero_of_head_unreachable
    (tail := tail) (head := head) (hdec 2) hhead

/-- The group-3 thread's pointwise mass is strictly below the exact
open-thread exit cost. -/
theorem q1OpenMass_lt_pc1ArcOpenCost
    (X : K3FractionalFlow tail head I)
    (hdec : ∀ i,
      PathDecomposition tail head I.source (I.terminal i)
        (I.demand i) (X.commodity i))
    (hm : I.m = 1) (hq : I.q = 1)
    (hopen : I.OpenRegime)
    (capArc : A) (hcapMid : X.Mid capArc)
    (hcapThird : X.commodity 2 capArc = 0)
    (W : PC1CutWitness X capArc)
    {a : A} (ha : a ∈ outCut tail head W.set) :
    X.q1TotalMass a +
        (I.q1Parameters hm hq hopen).beta * X.q1Mass3 a <
      pc1ArcOpenCost
        (I.q1Parameters hm hq hopen) X capArc a := by
  let p := I.q1Parameters hm hq hopen
  have htotal :=
    q1TotalMass_lt_pc1ArcOrdinaryCost
      X hm hq hopen capArc hcapMid W ha
  have hthird := (X.q1Mass_boxes hdec hm hq hopen a).2
  have hthirdNonneg := X.q1Mass3_nonneg a
  by_cases hcap : a = capArc
  · subst a
    have hthirdZero : X.q1Mass3 capArc = 0 := by
      simp [K3FractionalFlow.q1Mass3, hcapThird]
    rw [hthirdZero, mul_zero, add_zero]
    simpa [pc1ArcOpenCost, pc1ArcOrdinaryCost] using htotal
  · by_cases hthin : X.Thin a
    · unfold pc1ArcOrdinaryCost at htotal
      simp only [if_neg hcap, if_pos hthin] at htotal
      unfold pc1ArcOpenCost
      simp only [if_neg hcap, if_pos hthin]
      nlinarith [p.beta_pos,
        mul_le_mul_of_nonneg_left hthird p.beta_nonneg]
    · unfold pc1ArcOrdinaryCost at htotal
      simp only [if_neg hcap, if_neg hthin] at htotal
      unfold pc1ArcOpenCost
      simp only [if_neg hcap, if_neg hthin]
      nlinarith [p.beta_pos,
        mul_le_mul_of_nonneg_left hthird p.beta_nonneg]

/-- Positive entries and all exits retained in topological cut order. -/
noncomputable def pc1Select
    (X : K3FractionalFlow tail head I)
    (hdec : ∀ i,
      PathDecomposition tail head I.source (I.terminal i)
        (I.demand i) (X.commodity i))
    (hm : I.m = 1) (hq : I.q = 1)
    (hopen : I.OpenRegime)
    (capArc : A) (W : PC1CutWitness X capArc)
    (a : A) :
    Option
      (RunAtom
        (GroupedEntry (I.q1Parameters hm hq hopen)) A) := by
  classical
  if hin : a ∈ inCut tail head W.set then
    if hpositive : 0 < X.undiscountedLower a then
      exact some (.entry
        (q1GroupedEntryOf
          X hdec hm hq hopen a hpositive))
    else
      exact none
  else if hout : a ∈ outCut tail head W.set then
    exact some (.exit a)
  else
    exact none

theorem pc1Select_entry
    (X : K3FractionalFlow tail head I)
    (hdec : ∀ i,
      PathDecomposition tail head I.source (I.terminal i)
        (I.demand i) (X.commodity i))
    (hm : I.m = 1) (hq : I.q = 1)
    (hopen : I.OpenRegime)
    (capArc : A) (W : PC1CutWitness X capArc)
    {a : A} {entry : GroupedEntry
      (I.q1Parameters hm hq hopen)}
    (hselect :
      pc1Select X hdec hm hq hopen capArc W a =
        some (.entry entry)) :
    a ∈ inCut tail head W.set := by
  unfold pc1Select at hselect
  split at hselect
  · assumption
  · split at hselect <;> simp at hselect

theorem pc1Select_exit
    (X : K3FractionalFlow tail head I)
    (hdec : ∀ i,
      PathDecomposition tail head I.source (I.terminal i)
        (I.demand i) (X.commodity i))
    (hm : I.m = 1) (hq : I.q = 1)
    (hopen : I.OpenRegime)
    (capArc : A) (W : PC1CutWitness X capArc)
    {a x : A}
    (hselect :
      pc1Select X hdec hm hq hopen capArc W a =
        some (.exit x)) :
    a ∈ outCut tail head W.set := by
  unfold pc1Select at hselect
  split at hselect
  · split at hselect <;> simp at hselect
  · split at hselect
    · assumption
    · simp at hselect

theorem pc1Select_exit_origin
    (X : K3FractionalFlow tail head I)
    (hdec : ∀ i,
      PathDecomposition tail head I.source (I.terminal i)
        (I.demand i) (X.commodity i))
    (hm : I.m = 1) (hq : I.q = 1)
    (hopen : I.OpenRegime)
    (capArc : A) (W : PC1CutWitness X capArc)
    {a x : A}
    (hselect :
      pc1Select X hdec hm hq hopen capArc W a =
        some (.exit x)) :
    x = a := by
  unfold pc1Select at hselect
  split at hselect
  · split at hselect <;> simp at hselect
  · split at hselect
    · simpa using hselect.symm
    · simp at hselect

theorem pc1Select_none_entry
    (X : K3FractionalFlow tail head I)
    (hdec : ∀ i,
      PathDecomposition tail head I.source (I.terminal i)
        (I.demand i) (X.commodity i))
    (hm : I.m = 1) (hq : I.q = 1)
    (hopen : I.OpenRegime)
    (capArc : A) (W : PC1CutWitness X capArc)
    {position : A → ℕ}
    (order : OrderedCut
      (tail := tail) (head := head) position W.set)
    {a : A} (ha : a ∈ order.arcs)
    (hselect :
      pc1Select X hdec hm hq hopen capArc W a = none) :
    a ∈ inCut tail head W.set := by
  have hcross := (order.mem_iff a).mp ha
  rcases hcross with hin | hout
  · exact hin
  · have hnotin : a ∉ inCut tail head W.set :=
      Finset.disjoint_right.mp
        (OrderedCut.inCut_disjoint_outCut
          (tail := tail) (head := head) W.set) hout
    simp [pc1Select, hnotin, hout] at hselect

noncomputable def pc1Retention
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
    CutRetention order
      (GroupedEntry (I.q1Parameters hm hq hopen)) A where
  select := pc1Select X hdec hm hq hopen capArc W
  selected_entry := pc1Select_entry
    X hdec hm hq hopen capArc W
  selected_exit := pc1Select_exit
    X hdec hm hq hopen capArc W
  omitted_entry := pc1Select_none_entry
    X hdec hm hq hopen capArc W order

namespace PC1GraphWord

abbrev Atom (p : Parameters) (A : Type*) :=
  RunAtom (GroupedEntry p) A

noncomputable def atomNet
    (X : K3FractionalFlow tail head I) :
    Atom p A → ℝ
  | .entry entry => entry.totalMass
  | .exit a => -(X.q1TotalMass a)

noncomputable def atomThird
    (X : K3FractionalFlow tail head I) :
    Atom p A → ℝ
  | .entry entry => entry.mass3
  | .exit a => -(X.q1Mass3 a)

noncomputable def atomRaw
    (X : K3FractionalFlow tail head I) (capArc : A) :
    Atom p A → ℤ
  | .entry entry => entry.kind.target
  | .exit a => -((pc1Upper X capArc a).getD 0)

noncomputable def net
    (X : K3FractionalFlow tail head I)
    (word : List (Atom p A)) : ℝ :=
  (word.map (atomNet X)).sum

noncomputable def third
    (X : K3FractionalFlow tail head I)
    (word : List (Atom p A)) : ℝ :=
  (word.map (atomThird X)).sum

noncomputable def raw
    (X : K3FractionalFlow tail head I) (capArc : A)
    (word : List (Atom p A)) : ℤ :=
  (word.map (atomRaw X capArc)).sum

def exitArcs : List (Atom p A) → List A
  | [] => []
  | .entry _ :: rest => exitArcs rest
  | .exit a :: rest => a :: exitArcs rest

theorem exitArcs_append
    (left right : List (Atom p A)) :
    exitArcs (left ++ right) =
      exitArcs left ++ exitArcs right := by
  induction left with
  | nil => rfl
  | cons atom rest ih =>
      cases atom <;> simp [exitArcs, ih]

theorem exitArcs_map_exit (arcs : List A) :
    exitArcs
      (arcs.map fun a =>
        (RunAtom.exit a : Atom p A)) = arcs := by
  induction arcs with
  | nil => rfl
  | cons a rest ih => simp [exitArcs, ih]

theorem exitArcs_expand_block
    (block : RunBlock (GroupedEntry p) A) :
    exitArcs block.expand = block.gap := by
  simp [RunBlock.expand, exitArcs_append, exitArcs_map_exit]
  induction block.entries with
  | nil => rfl
  | cons entry rest ih => simp [exitArcs, ih]

theorem exitArcs_expand_blocks
    (blocks : List (RunBlock (GroupedEntry p) A)) :
    exitArcs (blocks.flatMap RunBlock.expand) =
      blocks.flatMap RunBlock.gap := by
  induction blocks with
  | nil => rfl
  | cons block rest ih =>
      simp [exitArcs_append, exitArcs_expand_block, ih]

theorem exitArcs_expand_compression
    (compression : RunCompression (GroupedEntry p) A) :
    exitArcs compression.expand =
      compression.blocks.flatMap RunBlock.gap ++
        compression.trailing := by
  simp [RunCompression.expand, exitArcs_append,
    exitArcs_expand_blocks, exitArcs_map_exit]

theorem net_append
    (X : K3FractionalFlow tail head I)
    (left right : List (Atom p A)) :
    net X (left ++ right) = net X left + net X right := by
  simp [net, List.map_append, List.sum_append]

theorem third_append
    (X : K3FractionalFlow tail head I)
    (left right : List (Atom p A)) :
    third X (left ++ right) =
      third X left + third X right := by
  simp [third, List.map_append, List.sum_append]

theorem raw_append
    (X : K3FractionalFlow tail head I) (capArc : A)
    (left right : List (Atom p A)) :
    raw X capArc (left ++ right) =
      raw X capArc left + raw X capArc right := by
  simp [raw, List.map_append, List.sum_append]

end PC1GraphWord

theorem pc1Select_atomNet
    (X : K3FractionalFlow tail head I)
    (hdec : ∀ i,
      PathDecomposition tail head I.source (I.terminal i)
        (I.demand i) (X.commodity i))
    (hm : I.m = 1) (hq : I.q = 1)
    (hopen : I.OpenRegime)
    (capArc : A) (W : PC1CutWitness X capArc)
    {a : A} {atom : PC1GraphWord.Atom
      (I.q1Parameters hm hq hopen) A}
    (hselect :
      pc1Select X hdec hm hq hopen capArc W a = some atom) :
    PC1GraphWord.atomNet X atom =
      OrderedCut.signedMass
        (tail := tail) (head := head)
        X.q1TotalMass W.set a := by
  classical
  unfold pc1Select at hselect
  split at hselect
  · rename_i hin
    split at hselect
    · rename_i hpositive
      simp only [Option.some.injEq] at hselect
      subst atom
      simp [PC1GraphWord.atomNet,
        OrderedCut.signedMass, hin]
    · simp at hselect
  · rename_i hnotin
    split at hselect
    · simp only [Option.some.injEq] at hselect
      subst atom
      simp [PC1GraphWord.atomNet,
        OrderedCut.signedMass, hnotin]
    · simp at hselect

theorem pc1Select_atomThird
    (X : K3FractionalFlow tail head I)
    (hdec : ∀ i,
      PathDecomposition tail head I.source (I.terminal i)
        (I.demand i) (X.commodity i))
    (hm : I.m = 1) (hq : I.q = 1)
    (hopen : I.OpenRegime)
    (capArc : A) (W : PC1CutWitness X capArc)
    {a : A} {atom : PC1GraphWord.Atom
      (I.q1Parameters hm hq hopen) A}
    (hselect :
      pc1Select X hdec hm hq hopen capArc W a = some atom) :
    PC1GraphWord.atomThird X atom =
      OrderedCut.signedMass
        (tail := tail) (head := head)
        X.q1Mass3 W.set a := by
  classical
  unfold pc1Select at hselect
  split at hselect
  · rename_i hin
    split at hselect
    · simp only [Option.some.injEq] at hselect
      subst atom
      simp [PC1GraphWord.atomThird,
        OrderedCut.signedMass, hin]
    · simp at hselect
  · rename_i hnotin
    split at hselect
    · simp only [Option.some.injEq] at hselect
      subst atom
      simp [PC1GraphWord.atomThird,
        OrderedCut.signedMass, hnotin]
    · simp at hselect

theorem pc1Select_none_total_nonneg
    (X : K3FractionalFlow tail head I)
    (hdec : ∀ i,
      PathDecomposition tail head I.source (I.terminal i)
        (I.demand i) (X.commodity i))
    (hm : I.m = 1) (hq : I.q = 1)
    (hopen : I.OpenRegime)
    (capArc : A) (W : PC1CutWitness X capArc)
    {position : A → ℕ}
    (order : OrderedCut
      (tail := tail) (head := head) position W.set)
    {a : A} (ha : a ∈ order.arcs)
    (hselect :
      pc1Select X hdec hm hq hopen capArc W a = none) :
    0 ≤ OrderedCut.signedMass
      (tail := tail) (head := head)
      X.q1TotalMass W.set a := by
  have hin :=
    pc1Select_none_entry
      X hdec hm hq hopen capArc W order ha hselect
  simp [OrderedCut.signedMass, hin,
    K3FractionalFlow.q1TotalMass]
  exact div_nonneg
    ((X.isFractional tail head).1 a) I.e2_pos.le

theorem pc1Select_none_third_nonneg
    (X : K3FractionalFlow tail head I)
    (hdec : ∀ i,
      PathDecomposition tail head I.source (I.terminal i)
        (I.demand i) (X.commodity i))
    (hm : I.m = 1) (hq : I.q = 1)
    (hopen : I.OpenRegime)
    (capArc : A) (W : PC1CutWitness X capArc)
    {position : A → ℕ}
    (order : OrderedCut
      (tail := tail) (head := head) position W.set)
    {a : A} (ha : a ∈ order.arcs)
    (hselect :
      pc1Select X hdec hm hq hopen capArc W a = none) :
    0 ≤ OrderedCut.signedMass
      (tail := tail) (head := head)
      X.q1Mass3 W.set a := by
  have hin :=
    pc1Select_none_entry
      X hdec hm hq hopen capArc W order ha hselect
  simp [OrderedCut.signedMass, hin]
  exact X.q1Mass3_nonneg a

noncomputable def pc1ArcRaw
    (X : K3FractionalFlow tail head I)
    (capArc : A) (W : PC1CutWitness X capArc) (a : A) : ℤ := by
  classical
  exact if a ∈ inCut tail head W.set then
    X.undiscountedLower a
  else -((pc1Upper X capArc a).getD 0)

theorem pc1Select_atomRaw
    (X : K3FractionalFlow tail head I)
    (hdec : ∀ i,
      PathDecomposition tail head I.source (I.terminal i)
        (I.demand i) (X.commodity i))
    (hm : I.m = 1) (hq : I.q = 1)
    (hopen : I.OpenRegime)
    (capArc : A) (W : PC1CutWitness X capArc)
    {a : A} {atom : PC1GraphWord.Atom
      (I.q1Parameters hm hq hopen) A}
    (hselect :
      pc1Select X hdec hm hq hopen capArc W a = some atom) :
    PC1GraphWord.atomRaw X capArc atom =
      pc1ArcRaw X capArc W a := by
  classical
  unfold pc1Select at hselect
  split at hselect
  · rename_i hin
    split at hselect
    · rename_i hpositive
      simp only [Option.some.injEq] at hselect
      subst atom
      change
        ((q1GroupedEntryOf
          X hdec hm hq hopen a hpositive).kind.target : ℤ) =
          pc1ArcRaw X capArc W a
      rw [q1GroupedEntryOf_target]
      simp [pc1ArcRaw, hin, X.q1Target_cast a hpositive]
    · simp at hselect
  · rename_i hnotin
    split at hselect
    · simp only [Option.some.injEq] at hselect
      subst atom
      simp [PC1GraphWord.atomRaw, pc1ArcRaw, hnotin]
    · simp at hselect

theorem pc1Select_none_raw_zero
    (X : K3FractionalFlow tail head I)
    (hdec : ∀ i,
      PathDecomposition tail head I.source (I.terminal i)
        (I.demand i) (X.commodity i))
    (hm : I.m = 1) (hq : I.q = 1)
    (hopen : I.OpenRegime)
    (capArc : A) (W : PC1CutWitness X capArc)
    {position : A → ℕ}
    (order : OrderedCut
      (tail := tail) (head := head) position W.set)
    {a : A} (ha : a ∈ order.arcs)
    (hselect :
      pc1Select X hdec hm hq hopen capArc W a = none) :
    pc1ArcRaw X capArc W a = 0 := by
  have hin :=
    pc1Select_none_entry
      X hdec hm hq hopen capArc W order ha hselect
  have hnotpositive :
      ¬0 < X.undiscountedLower a := by
    intro hpositive
    simp [pc1Select, hin, hpositive] at hselect
  have hzero : X.undiscountedLower a = 0 := by
    have hnonneg := X.undiscountedLower_nonneg a
    omega
  simp [pc1ArcRaw, hin, hzero]

theorem pc1Retention_exitArcs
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
    PC1GraphWord.exitArcs
        (pc1Retention
          X hdec hm hq hopen capArc W order).retained =
      order.arcs.filter
        (fun a => a ∈ outCut tail head W.set) := by
  let retention :=
    pc1Retention X hdec hm hq hopen capArc W order
  change
    PC1GraphWord.exitArcs
        (order.arcs.filterMap
          (pc1Select X hdec hm hq hopen capArc W)) =
      order.arcs.filter
        (fun a => a ∈ outCut tail head W.set)
  induction order.arcs with
  | nil => rfl
  | cons a rest ih =>
      by_cases hin : a ∈ inCut tail head W.set
      · by_cases hpositive : 0 < X.undiscountedLower a
        · have hselect :
              pc1Select X hdec hm hq hopen capArc W a =
                some (.entry
                  (q1GroupedEntryOf
                    X hdec hm hq hopen a hpositive)) := by
            simp [pc1Select, hin, hpositive]
          have hnotout : a ∉ outCut tail head W.set :=
            Finset.disjoint_left.mp
              (OrderedCut.inCut_disjoint_outCut
                (tail := tail) (head := head) W.set) hin
          simp only [List.filterMap_cons, hselect,
            PC1GraphWord.exitArcs, List.filter_cons, ih]
          simp [hnotout]
        · have hselect :
              pc1Select X hdec hm hq hopen capArc W a = none := by
            simp [pc1Select, hin, hpositive]
          have hnotout : a ∉ outCut tail head W.set :=
            Finset.disjoint_left.mp
              (OrderedCut.inCut_disjoint_outCut
                (tail := tail) (head := head) W.set) hin
          simp only [List.filterMap_cons, hselect,
            PC1GraphWord.exitArcs, List.filter_cons, ih]
          simp [hnotout]
      · by_cases hout : a ∈ outCut tail head W.set
        · have hselect :
              pc1Select X hdec hm hq hopen capArc W a =
                some (.exit a) := by
            simp [pc1Select, hin, hout]
          simp only [List.filterMap_cons, hselect,
            PC1GraphWord.exitArcs, List.filter_cons, ih]
          simp [hout]
        · have hselect :
              pc1Select X hdec hm hq hopen capArc W a = none := by
            simp [pc1Select, hin, hout]
          simp only [List.filterMap_cons, hselect,
            PC1GraphWord.exitArcs, List.filter_cons, ih]
          simp [hout]

/-- The concatenation of every compressed PC1 gap is exactly the
outgoing cut in ordered-list order. -/
theorem pc1Compression_exitArcs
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
    let compression :=
      compress
        (pc1Retention
          X hdec hm hq hopen capArc W order).retained
    compression.blocks.flatMap RunBlock.gap ++
        compression.trailing =
      order.arcs.filter
        (fun a => a ∈ outCut tail head W.set) := by
  let retention :=
    pc1Retention X hdec hm hq hopen capArc W order
  let compression := compress retention.retained
  have hexpand :
      compression.expand = retention.retained :=
    compress_expand retention.retained
  have hexit := congrArg PC1GraphWord.exitArcs hexpand
  rw [PC1GraphWord.exitArcs_expand_compression] at hexit
  rw [pc1Retention_exitArcs
    X hdec hm hq hopen capArc W order] at hexit
  exact hexit

theorem pc1Compression_exits_nodup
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
    let compression :=
      compress
        (pc1Retention
          X hdec hm hq hopen capArc W order).retained
    (compression.blocks.flatMap RunBlock.gap ++
      compression.trailing).Nodup := by
  dsimp only
  rw [pc1Compression_exitArcs
    X hdec hm hq hopen capArc W order]
  exact order.nodup.filter _

theorem pc1Compression_exits_out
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
    let compression :=
      compress
        (pc1Retention
          X hdec hm hq hopen capArc W order).retained
    ∀ a ∈ compression.blocks.flatMap RunBlock.gap ++
        compression.trailing,
      a ∈ outCut tail head W.set := by
  dsimp only
  intro a ha
  rw [pc1Compression_exitArcs
    X hdec hm hq hopen capArc W order] at ha
  simpa using (List.mem_filter.mp ha).2

theorem pc1Compression_cap_mem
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
    let compression :=
      compress
        (pc1Retention
          X hdec hm hq hopen capArc W order).retained
    capArc ∈ compression.blocks.flatMap RunBlock.gap ++
        compression.trailing := by
  dsimp only
  rw [pc1Compression_exitArcs
    X hdec hm hq hopen capArc W order]
  apply List.mem_filter.mpr
  refine ⟨(order.mem_iff capArc).mpr
    (Or.inr W.designated_exit), ?_⟩
  simp [W.designated_exit]

end K3.Q1

end Msverify

/-
# S2XGraph.lean — exact graph-level S2X witness alphabet

This is the graph side of Q1-01.  It defines the q=1 S2X upper profile,
literal strict Hoffman witnesses, and the normalized retained entry/exit
letters.  The ordered-word and frame construction is completed in
`S2XCorrespondence.lean`.
-/
import Msverify.K3.Q1.Retention

namespace Msverify

open K3Instance K3FractionalFlow

variable {V A : Type*} [Fintype V] [Fintype A]
variable [DecidableEq V] [DecidableEq A]
variable {tail head : A → V}
variable {I : K3Instance tail head}

/-- The S2X profile: cap one below `d₃`, cap two below
`2c+ρ₂`, and infinity above that range. -/
noncomputable def s2xUpper
    (X : K3FractionalFlow tail head I) (a : A) : ExtendedUpper := by
  classical
  exact if X.Thin a then some 1
    else if X.aggregate a < 2 * I.c + I.rho2 then some 2
    else none

/-- A literal finite strict Hoffman obstruction to the S2X profile. -/
structure S2XCutWitness
    (X : K3FractionalFlow tail head I) where
  set : Finset V
  finite :
    ∀ a ∈ outCut tail head set, s2xUpper X a ≠ none
  violation :
    (∑ a ∈ outCut tail head set,
        (s2xUpper X a).getD 0) + 1 ≤
      (∑ v ∈ set, absorbedSupply tail head I v) +
        ∑ a ∈ inCut tail head set, X.undiscountedLower a

theorem S2XCutWitness.exit_thin_or_wide
    (X : K3FractionalFlow tail head I)
    (W : S2XCutWitness X)
    (a : A) (ha : a ∈ outCut tail head W.set) :
    X.Thin a ∨ X.aggregate a < 2 * I.c + I.rho2 := by
  by_cases hthin : X.Thin a
  · exact Or.inl hthin
  · right
    have hfinite := W.finite a ha
    unfold s2xUpper at hfinite
    simp only [if_neg hthin] at hfinite
    by_contra hwide
    simp [hwide] at hfinite

theorem S2XCutWitness.upper_point_of_thin
    (X : K3FractionalFlow tail head I)
    (W : S2XCutWitness X)
    (a : A) (_ha : a ∈ outCut tail head W.set)
    (hthin : X.Thin a) :
    (s2xUpper X a).getD 0 = 1 := by
  classical
  simp [s2xUpper, hthin]

theorem S2XCutWitness.upper_point_of_not_thin
    (X : K3FractionalFlow tail head I)
    (W : S2XCutWitness X)
    (a : A) (ha : a ∈ outCut tail head W.set)
    (hthin : ¬X.Thin a) :
    (s2xUpper X a).getD 0 = 2 := by
  classical
  have hwide :=
    (W.exit_thin_or_wide X a ha).resolve_left hthin
  simp [s2xUpper, hthin, hwide]

namespace K3.Q1

/-- The normalized S2X exit letter attached to one graph arc. -/
noncomputable def s2xExitMass
    (X : K3FractionalFlow tail head I)
    (hm : I.m = 1) (hq : I.q = 1)
    (hopen : I.OpenRegime)
    (W : S2XCutWitness X)
    (a : A) (ha : a ∈ outCut tail head W.set) :
    S2XExitMass (I.q1Parameters hm hq hopen) := by
  let p := I.q1Parameters hm hq hopen
  let normalized : ℝ := X.aggregate a / I.c
  have hc : 0 < I.c := I.e2_pos
  by_cases hthin : X.Thin a
  · refine {
      gap := ⟨1, 0⟩
      net := -normalized
      thirdNet := -(X.q1Mass3 a)
      score_le_net := ?_
      raw_pos := by simp [S2XGap.raw] }
    have hd3 : I.d3 = I.c := (I.c_eq_d3_of_m_eq_one hm).symm
    unfold K3FractionalFlow.Thin at hthin
    rw [hd3] at hthin
    have hnormalized : normalized < 1 := by
      unfold normalized
      apply (div_lt_one hc).2
      exact hthin
    dsimp [normalized] at hnormalized ⊢
    simp [S2XGap.adjusted]
    linarith
  · have hwide :
        X.aggregate a < 2 * I.c + I.rho2 :=
      (W.exit_thin_or_wide X a ha).resolve_left hthin
    refine {
      gap := ⟨0, 1⟩
      net := -normalized
      thirdNet := -(X.q1Mass3 a)
      score_le_net := ?_
      raw_pos := by simp [S2XGap.raw] }
    have hnormalized :
        normalized < 2 + (I.q1Parameters hm hq hopen).beta := by
      unfold normalized
      simp only [K3Instance.q1Parameters_beta]
      apply (div_lt_iff₀ hc).2
      have hscale :
          (2 + I.rho2 / I.c) * I.c =
            2 * I.c + I.rho2 := by
        field_simp [ne_of_gt hc]
      rw [hscale]
      exact hwide
    dsimp [normalized] at hnormalized ⊢
    simp [S2XGap.adjusted]
    linarith

@[simp] theorem s2xExitMass_net
    (X : K3FractionalFlow tail head I)
    (hm : I.m = 1) (hq : I.q = 1)
    (hopen : I.OpenRegime)
    (W : S2XCutWitness X)
    (a : A) (ha : a ∈ outCut tail head W.set) :
    (s2xExitMass X hm hq hopen W a ha).net =
      -(X.q1TotalMass a) := by
  classical
  by_cases hthin : X.Thin a
  · simp [s2xExitMass, hthin,
      K3FractionalFlow.q1TotalMass]
  · simp [s2xExitMass, hthin,
      K3FractionalFlow.q1TotalMass]

@[simp] theorem s2xExitMass_raw
    (X : K3FractionalFlow tail head I)
    (hm : I.m = 1) (hq : I.q = 1)
    (hopen : I.OpenRegime)
    (W : S2XCutWitness X)
    (a : A) (ha : a ∈ outCut tail head W.set) :
    (s2xExitMass X hm hq hopen W a ha).gap.raw =
      (s2xUpper X a).getD 0 := by
  unfold s2xExitMass
  by_cases hthin : X.Thin a
  · simp [hthin, S2XGap.raw, s2xUpper]
  · have hwide :=
      (W.exit_thin_or_wide X a ha).resolve_left hthin
    simp [hthin, hwide, S2XGap.raw, s2xUpper]

@[simp] theorem s2xExitMass_thirdNet
    (X : K3FractionalFlow tail head I)
    (hm : I.m = 1) (hq : I.q = 1)
    (hopen : I.OpenRegime)
    (W : S2XCutWitness X)
    (a : A) (ha : a ∈ outCut tail head W.set) :
    (s2xExitMass X hm hq hopen W a ha).thirdNet =
      -(X.q1Mass3 a) := by
  classical
  by_cases hthin : X.Thin a <;>
    simp [s2xExitMass, hthin]

/-- Canonical choice of the exact grouped row supplied by
`exists_q1GroupedEntry`. -/
noncomputable def q1GroupedEntryOf
    (X : K3FractionalFlow tail head I)
    (hdec : ∀ i,
      PathDecomposition tail head I.source (I.terminal i)
        (I.demand i) (X.commodity i))
    (hm : I.m = 1) (hq : I.q = 1)
    (hopen : I.OpenRegime)
    (a : A) (hpositive : 0 < X.undiscountedLower a) :
    GroupedEntry (I.q1Parameters hm hq hopen) :=
  Classical.choose
    (X.exists_q1GroupedEntry hdec hm hq hopen a hpositive)

theorem q1GroupedEntryOf_spec
    (X : K3FractionalFlow tail head I)
    (hdec : ∀ i,
      PathDecomposition tail head I.source (I.terminal i)
        (I.demand i) (X.commodity i))
    (hm : I.m = 1) (hq : I.q = 1)
    (hopen : I.OpenRegime)
    (a : A) (hpositive : 0 < X.undiscountedLower a) :
    let e := q1GroupedEntryOf
      X hdec hm hq hopen a hpositive
    e.mass12 = X.q1Mass12 a ∧
      e.mass3 = X.q1Mass3 a ∧
      e.kind.target = X.q1Target a :=
  Classical.choose_spec
    (X.exists_q1GroupedEntry hdec hm hq hopen a hpositive)

@[simp] theorem q1GroupedEntryOf_totalMass
    (X : K3FractionalFlow tail head I)
    (hdec : ∀ i,
      PathDecomposition tail head I.source (I.terminal i)
        (I.demand i) (X.commodity i))
    (hm : I.m = 1) (hq : I.q = 1)
    (hopen : I.OpenRegime)
    (a : A) (hpositive : 0 < X.undiscountedLower a) :
    (q1GroupedEntryOf
      X hdec hm hq hopen a hpositive).totalMass =
        X.q1TotalMass a := by
  have hspec :=
    q1GroupedEntryOf_spec X hdec hm hq hopen a hpositive
  unfold GroupedEntry.totalMass
  rw [hspec.1, hspec.2.1]
  exact X.q1Mass_total a

@[simp] theorem q1GroupedEntryOf_mass3
    (X : K3FractionalFlow tail head I)
    (hdec : ∀ i,
      PathDecomposition tail head I.source (I.terminal i)
        (I.demand i) (X.commodity i))
    (hm : I.m = 1) (hq : I.q = 1)
    (hopen : I.OpenRegime)
    (a : A) (hpositive : 0 < X.undiscountedLower a) :
    (q1GroupedEntryOf
      X hdec hm hq hopen a hpositive).mass3 =
        X.q1Mass3 a :=
  (q1GroupedEntryOf_spec
    X hdec hm hq hopen a hpositive).2.1

@[simp] theorem q1GroupedEntryOf_target
    (X : K3FractionalFlow tail head I)
    (hdec : ∀ i,
      PathDecomposition tail head I.source (I.terminal i)
        (I.demand i) (X.commodity i))
    (hm : I.m = 1) (hq : I.q = 1)
    (hopen : I.OpenRegime)
    (a : A) (hpositive : 0 < X.undiscountedLower a) :
    (q1GroupedEntryOf
      X hdec hm hq hopen a hpositive).kind.target =
        X.q1Target a :=
  (q1GroupedEntryOf_spec
    X hdec hm hq hopen a hpositive).2.2

/-- Retain all exits and precisely the positive-target entries. -/
noncomputable def s2xSelect
    (X : K3FractionalFlow tail head I)
    (hdec : ∀ i,
      PathDecomposition tail head I.source (I.terminal i)
        (I.demand i) (X.commodity i))
    (hm : I.m = 1) (hq : I.q = 1)
    (hopen : I.OpenRegime)
    (W : S2XCutWitness X) (a : A) :
    Option
      (S2XRetainedAtom (I.q1Parameters hm hq hopen)) := by
  classical
  if hin : a ∈ inCut tail head W.set then
    if hpositive : 0 < X.undiscountedLower a then
      exact some (.entry
        (q1GroupedEntryOf X hdec hm hq hopen a hpositive))
    else exact none
  else if hout : a ∈ outCut tail head W.set then
    exact some (.exit
      (s2xExitMass X hm hq hopen W a hout))
  else exact none

theorem s2xSelect_entry
    (X : K3FractionalFlow tail head I)
    (hdec : ∀ i,
      PathDecomposition tail head I.source (I.terminal i)
        (I.demand i) (X.commodity i))
    (hm : I.m = 1) (hq : I.q = 1)
    (hopen : I.OpenRegime)
    (W : S2XCutWitness X)
    {a : A} {entry : GroupedEntry
      (I.q1Parameters hm hq hopen)}
    (hselect :
      s2xSelect X hdec hm hq hopen W a =
        some (.entry entry)) :
    a ∈ inCut tail head W.set := by
  classical
  unfold s2xSelect at hselect
  split at hselect
  · assumption
  · split at hselect <;> simp at hselect

theorem s2xSelect_exit
    (X : K3FractionalFlow tail head I)
    (hdec : ∀ i,
      PathDecomposition tail head I.source (I.terminal i)
        (I.demand i) (X.commodity i))
    (hm : I.m = 1) (hq : I.q = 1)
    (hopen : I.OpenRegime)
    (W : S2XCutWitness X)
    {a : A} {exit : S2XExitMass
      (I.q1Parameters hm hq hopen)}
    (hselect :
      s2xSelect X hdec hm hq hopen W a =
        some (.exit exit)) :
    a ∈ outCut tail head W.set := by
  classical
  unfold s2xSelect at hselect
  split at hselect
  · split at hselect <;> simp at hselect
  · split at hselect
    · assumption
    · simp at hselect

theorem s2xSelect_none_entry
    (X : K3FractionalFlow tail head I)
    (hdec : ∀ i,
      PathDecomposition tail head I.source (I.terminal i)
        (I.demand i) (X.commodity i))
    (hm : I.m = 1) (hq : I.q = 1)
    (hopen : I.OpenRegime)
    (W : S2XCutWitness X)
    {position : A → ℕ}
    {order : OrderedCut
      (tail := tail) (head := head) position W.set}
    {a : A} (ha : a ∈ order.arcs)
    (hselect :
      s2xSelect X hdec hm hq hopen W a = none) :
    a ∈ inCut tail head W.set := by
  classical
  have hcross := (order.mem_iff a).mp ha
  rcases hcross with hin | hout
  · exact hin
  · unfold s2xSelect at hselect
    have hnotin : a ∉ inCut tail head W.set :=
      Finset.disjoint_right.mp
        (OrderedCut.inCut_disjoint_outCut
          (tail := tail) (head := head) W.set) hout
    simp [hnotin, hout] at hselect

/-- The exact target-zero deletion map as a `CutRetention`. -/
noncomputable def s2xRetention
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
    CutRetention order
      (GroupedEntry (I.q1Parameters hm hq hopen))
      (S2XExitMass (I.q1Parameters hm hq hopen)) where
  select := s2xSelect X hdec hm hq hopen W
  selected_entry := s2xSelect_entry X hdec hm hq hopen W
  selected_exit := s2xSelect_exit X hdec hm hq hopen W
  omitted_entry := s2xSelect_none_entry
    X hdec hm hq hopen W

theorem s2xSelect_atomNet
    (X : K3FractionalFlow tail head I)
    (hdec : ∀ i,
      PathDecomposition tail head I.source (I.terminal i)
        (I.demand i) (X.commodity i))
    (hm : I.m = 1) (hq : I.q = 1)
    (hopen : I.OpenRegime)
    (W : S2XCutWitness X)
    {a : A} {atom : S2XRetainedAtom
      (I.q1Parameters hm hq hopen)}
    (hselect :
      s2xSelect X hdec hm hq hopen W a = some atom) :
    S2XRetained.atomNet atom =
      OrderedCut.signedMass
        (tail := tail) (head := head)
        X.q1TotalMass W.set a := by
  classical
  unfold s2xSelect at hselect
  split at hselect
  · rename_i hin
    split at hselect
    · rename_i hpositive
      simp only [Option.some.injEq, RunAtom.entry.injEq] at hselect
      subst atom
      have hnotout : a ∉ outCut tail head W.set :=
        Finset.disjoint_left.mp
          (OrderedCut.inCut_disjoint_outCut
            (tail := tail) (head := head) W.set) hin
      simp [S2XRetained.atomNet,
        OrderedCut.signedMass, hin, hnotout]
    · simp at hselect
  · rename_i hnotin
    split at hselect
    · rename_i hout
      simp only [Option.some.injEq, RunAtom.exit.injEq] at hselect
      subst atom
      simp [S2XRetained.atomNet,
        OrderedCut.signedMass, hnotin,
        s2xExitMass_net]
    · simp at hselect

theorem s2xSelect_atomThird
    (X : K3FractionalFlow tail head I)
    (hdec : ∀ i,
      PathDecomposition tail head I.source (I.terminal i)
        (I.demand i) (X.commodity i))
    (hm : I.m = 1) (hq : I.q = 1)
    (hopen : I.OpenRegime)
    (W : S2XCutWitness X)
    {a : A} {atom : S2XRetainedAtom
      (I.q1Parameters hm hq hopen)}
    (hselect :
      s2xSelect X hdec hm hq hopen W a = some atom) :
    S2XRetained.atomThird atom =
      OrderedCut.signedMass
        (tail := tail) (head := head)
        X.q1Mass3 W.set a := by
  classical
  unfold s2xSelect at hselect
  split at hselect
  · rename_i hin
    split at hselect
    · rename_i hpositive
      simp only [Option.some.injEq] at hselect
      subst atom
      simp [S2XRetained.atomThird,
        OrderedCut.signedMass, hin]
    · simp at hselect
  · rename_i hnotin
    split at hselect
    · rename_i hout
      simp only [Option.some.injEq] at hselect
      subst atom
      simp [S2XRetained.atomThird,
        OrderedCut.signedMass, hnotin,
        s2xExitMass_thirdNet]
    · simp at hselect

theorem s2xSelect_none_total_nonneg
    (X : K3FractionalFlow tail head I)
    (hdec : ∀ i,
      PathDecomposition tail head I.source (I.terminal i)
        (I.demand i) (X.commodity i))
    (hm : I.m = 1) (hq : I.q = 1)
    (hopen : I.OpenRegime)
    (W : S2XCutWitness X)
    {position : A → ℕ}
    (order : OrderedCut
      (tail := tail) (head := head) position W.set)
    {a : A} (ha : a ∈ order.arcs)
    (hselect :
      s2xSelect X hdec hm hq hopen W a = none) :
    0 ≤ OrderedCut.signedMass
      (tail := tail) (head := head)
      X.q1TotalMass W.set a := by
  have hin :=
    s2xSelect_none_entry X hdec hm hq hopen W ha hselect
  simp [OrderedCut.signedMass, hin,
    K3FractionalFlow.q1TotalMass]
  exact div_nonneg
    ((X.isFractional tail head).1 a) I.e2_pos.le

theorem s2xSelect_none_third_nonneg
    (X : K3FractionalFlow tail head I)
    (hdec : ∀ i,
      PathDecomposition tail head I.source (I.terminal i)
        (I.demand i) (X.commodity i))
    (hm : I.m = 1) (hq : I.q = 1)
    (hopen : I.OpenRegime)
    (W : S2XCutWitness X)
    {position : A → ℕ}
    (order : OrderedCut
      (tail := tail) (head := head) position W.set)
    {a : A} (ha : a ∈ order.arcs)
    (hselect :
      s2xSelect X hdec hm hq hopen W a = none) :
    0 ≤ OrderedCut.signedMass
      (tail := tail) (head := head)
      X.q1Mass3 W.set a := by
  have hin :=
    s2xSelect_none_entry X hdec hm hq hopen W ha hselect
  simp [OrderedCut.signedMass, hin]
  exact X.q1Mass3_nonneg a

/-- Signed integral contribution of one crossing arc to the strict S2X
Hoffman inequality. -/
noncomputable def s2xArcRaw
    (X : K3FractionalFlow tail head I)
    (W : S2XCutWitness X) (a : A) : ℤ := by
  classical
  exact if a ∈ inCut tail head W.set then
    X.undiscountedLower a
  else -((s2xUpper X a).getD 0)

theorem s2xSelect_atomRaw
    (X : K3FractionalFlow tail head I)
    (hdec : ∀ i,
      PathDecomposition tail head I.source (I.terminal i)
        (I.demand i) (X.commodity i))
    (hm : I.m = 1) (hq : I.q = 1)
    (hopen : I.OpenRegime)
    (W : S2XCutWitness X)
    {a : A} {atom : S2XRetainedAtom
      (I.q1Parameters hm hq hopen)}
    (hselect :
      s2xSelect X hdec hm hq hopen W a = some atom) :
    S2XRetained.atomRaw atom = s2xArcRaw X W a := by
  classical
  unfold s2xSelect at hselect
  split at hselect
  · rename_i hin
    split at hselect
    · rename_i hpositive
      simp only [Option.some.injEq] at hselect
      subst atom
      change
        ((q1GroupedEntryOf
          X hdec hm hq hopen a hpositive).kind.target : ℤ) =
          s2xArcRaw X W a
      rw [q1GroupedEntryOf_target]
      unfold s2xArcRaw
      simp [hin, X.q1Target_cast a hpositive]
    · simp at hselect
  · rename_i hnotin
    split at hselect
    · rename_i hout
      simp only [Option.some.injEq] at hselect
      subst atom
      unfold S2XRetained.atomRaw s2xArcRaw
      simp [hnotin, s2xExitMass_raw]
    · simp at hselect

theorem s2xSelect_none_raw_zero
    (X : K3FractionalFlow tail head I)
    (hdec : ∀ i,
      PathDecomposition tail head I.source (I.terminal i)
        (I.demand i) (X.commodity i))
    (hm : I.m = 1) (hq : I.q = 1)
    (hopen : I.OpenRegime)
    (W : S2XCutWitness X)
    {position : A → ℕ}
    (order : OrderedCut
      (tail := tail) (head := head) position W.set)
    {a : A} (ha : a ∈ order.arcs)
    (hselect :
      s2xSelect X hdec hm hq hopen W a = none) :
    s2xArcRaw X W a = 0 := by
  have hin :=
    s2xSelect_none_entry X hdec hm hq hopen W ha hselect
  have hnotpositive :
      ¬0 < X.undiscountedLower a := by
    intro hpositive
    unfold s2xSelect at hselect
    simp [hin, hpositive] at hselect
  have hzero :
      X.undiscountedLower a = 0 := by
    have hnonneg := X.undiscountedLower_nonneg a
    omega
  simp [s2xArcRaw, hin, hzero]

end K3.Q1

end Msverify

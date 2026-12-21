/-
# ThinCoLocation.lean — Stage 3 / K21

This file derives the labelled-path thin co-location controls from the
fully formalized K20 carriers.  In the absorbed `m=1` regime the third unit
is extracted first, the residual ordinary carrier is formed explicitly,
and only then are the first two labelled paths selected.
-/
import Msverify.K3.Core.FinalCap
import Msverify.K3.Core.TwoPathSelection

namespace Msverify

variable {V A : Type*} [Fintype V] [Fintype A]
variable [DecidableEq V] [DecidableEq A]
variable {tail head : A → V}
variable {I : K3Instance tail head}

/-- Exact K21 data in the ordinary carrier regime. -/
structure ThinPairControl
    (X : K3FractionalFlow tail head I) where
  cappedCarrier :
    ThinCappedCarrier X (lowerSupply tail head I)
  firstPath :
    DirectedPath tail head I.source (I.terminal 0)
  secondPath :
    DirectedPath tail head I.source (I.terminal 1)
  dominated :
    ∀ a,
      firstPath.flow a + secondPath.flow a ≤
        cappedCarrier.carrier a
  thin_total_le_one :
    ∀ a, X.Thin a →
      firstPath.flow a + secondPath.flow a ≤ 1

/-- **K21 / FC-C, `m ≥ 2`.**  The two labelled paths can be selected from
the K20 carrier and cannot share any thin arc. -/
theorem thinCoLocation_m_ge_two
    (X : K3FractionalFlow tail head I)
    (hdec : ∀ i,
      PathDecomposition tail head I.source (I.terminal i)
        (I.demand i) (X.commodity i))
    (hm : (2 : ℤ) ≤ I.m) :
    Nonempty (ThinPairControl X) := by
  classical
  let C :=
    Classical.choice (finalCap_m_ge_two X hdec hm)
  obtain ⟨Q, R, hdom, _⟩ :=
    twoPathSelection C.carrier C.nonneg C.divergence
      (∅ : Finset A) (by simp)
  refine ⟨{
    cappedCarrier := C
    firstPath := Q
    secondPath := R
    dominated := hdom
    thin_total_le_one := ?_ }⟩
  intro a hthin
  exact (hdom a).trans (C.thin_cap a hthin)

/-- Exact K21 data in the absorbed carrier regime. -/
structure ThinTripleControl
    (X : K3FractionalFlow tail head I) where
  cappedAbsorbed :
    ThinCappedCarrier X (absorbedSupply tail head I)
  thirdPath :
    DirectedPath tail head I.source (I.terminal 2)
  thirdPath_positive :
    ∀ a ∈ thirdPath.arcs, 0 < cappedAbsorbed.carrier a
  residual : A → ℤ
  residual_eq :
    residual =
      subtractPath tail head cappedAbsorbed.carrier thirdPath
  residual_nonneg : ∀ a, 0 ≤ residual a
  residual_divergence :
    ∀ v, div tail head residual v = lowerSupply tail head I v
  firstPath :
    DirectedPath tail head I.source (I.terminal 0)
  secondPath :
    DirectedPath tail head I.source (I.terminal 1)
  residual_dominated :
    ∀ a, firstPath.flow a + secondPath.flow a ≤ residual a
  absorbed_dominated :
    ∀ a,
      firstPath.flow a + secondPath.flow a + thirdPath.flow a ≤
        cappedAbsorbed.carrier a
  thin_total_le_one :
    ∀ a, X.Thin a →
      firstPath.flow a + secondPath.flow a + thirdPath.flow a ≤ 1

/-- **K21 / FC-C, `m=1`.**  After extracting a designated third-terminal
unit, the selected first/second paths and that unit have total multiplicity
at most one on every thin arc.  Thus no pair among them shares a thin arc. -/
theorem thinCoLocation_m_eq_one
    (X : K3FractionalFlow tail head I)
    (hdec : ∀ i,
      PathDecomposition tail head I.source (I.terminal i)
        (I.demand i) (X.commodity i))
    (hm : I.m = 1) :
    Nonempty (ThinTripleControl X) := by
  classical
  let C :=
    Classical.choice (finalCap_m_eq_one X hdec hm)
  have hmulti :
      IntegralMultiflow tail head I.source I.terminal
        (absorbedUnitDemand I) C.carrier := by
    constructor
    · exact C.nonneg
    · intro v
      rw [C.divergence v, absorbedSupply_eq_intMultiflowBalance]
  obtain ⟨P, hPpositive⟩ :=
    exists_positive_directedPath tail head I.dag
      (absorbedUnitDemand_pos (I := I)) I.terminal_ne_source hmulti 2
  let n : A → ℤ :=
    subtractPath tail head C.carrier P
  have hnnonneg : ∀ a, 0 ≤ n a :=
    fun a =>
      subtractPath_nonneg tail head C.nonneg P hPpositive a
  have hndiv :
      ∀ v, div tail head n v = lowerSupply tail head I v := by
    intro v
    dsimp [n]
    rw [div_subtractPath, C.divergence,
      absorbedSupply_sub_third]
  obtain ⟨Q, R, hdom, _⟩ :=
    twoPathSelection n hnnonneg hndiv
      (∅ : Finset A) (by simp)
  have habsorbed :
      ∀ a,
        Q.flow a + R.flow a + P.flow a ≤ C.carrier a := by
    intro a
    have h := hdom a
    dsimp [n, subtractPath] at h
    omega
  refine ⟨{
    cappedAbsorbed := C
    thirdPath := P
    thirdPath_positive := hPpositive
    residual := n
    residual_eq := rfl
    residual_nonneg := hnnonneg
    residual_divergence := hndiv
    firstPath := Q
    secondPath := R
    residual_dominated := hdom
    absorbed_dominated := habsorbed
    thin_total_le_one := ?_ }⟩
  intro a hthin
  exact (habsorbed a).trans (C.thin_cap a hthin)

/-- The ordinary K21 multiplicity bound explicitly rules out sharing. -/
theorem ThinPairControl.no_share
    {X : K3FractionalFlow tail head I}
    (C : ThinPairControl X)
    (a : A) (hthin : X.Thin a) :
    ¬(C.firstPath.flow a = 1 ∧ C.secondPath.flow a = 1) := by
  rintro ⟨hQ, hR⟩
  have h := C.thin_total_le_one a hthin
  omega

/-- The absorbed K21 multiplicity bound explicitly rules out each of the
three possible pairwise co-locations. -/
theorem ThinTripleControl.no_pair_share
    {X : K3FractionalFlow tail head I}
    (C : ThinTripleControl X)
    (a : A) (hthin : X.Thin a) :
    ¬(C.firstPath.flow a = 1 ∧ C.secondPath.flow a = 1) ∧
    ¬(C.firstPath.flow a = 1 ∧ C.thirdPath.flow a = 1) ∧
    ¬(C.secondPath.flow a = 1 ∧ C.thirdPath.flow a = 1) := by
  have htotal := C.thin_total_le_one a hthin
  have hQnonneg := C.firstPath.flow_nonneg a
  have hRnonneg := C.secondPath.flow_nonneg a
  have hPnonneg := C.thirdPath.flow_nonneg a
  constructor
  · rintro ⟨hQ, hR⟩
    omega
  constructor
  · rintro ⟨hQ, hP⟩
    omega
  · rintro ⟨hR, hP⟩
    omega

end Msverify

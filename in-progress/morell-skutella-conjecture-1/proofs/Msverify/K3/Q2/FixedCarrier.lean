/-
# FixedCarrier.lean — Q2-09b fixed-carrier path rounding

For a fixed integral absorbed carrier, the lower bounds forcing the
third-terminal unit onto doubled mid arcs and the upper bounds keeping that
unit inside the carrier are integral.  Hence a feasible real unit flow in
this box rounds to an integral unit flow, which is exactly one stored path
on the finite DAG.

This proves only fixed-carrier fiber integrality.  It does not choose an
integral carrier with a nonempty fiber and therefore does not prove Q2-09.
-/
import Msverify.K3.Q2.Foundation
import Msverify.Shared.IntegralFlowDecomposition
import Msverify.Shared.IntegralPathDecomposition

namespace Msverify.K3.Q2.FixedCarrier

open Msverify
open K3Instance K3FractionalFlow
open Foundation

variable {V A : Type*} [Fintype V] [Fintype A]
variable [DecidableEq V] [DecidableEq A]
variable {tail head : A → V}
variable {I : K3Instance tail head}

/-- Lower bound for the fractional third-terminal label: a mid arc carrying
two carrier units must carry the third-terminal unit. -/
noncomputable def labelLower
    (X : K3FractionalFlow tail head I)
    (carrier : A → ℤ) (a : A) : ℤ := by
  classical
  exact if X.Mid a then max (carrier a - 1) 0 else 0

/-- Upper bound for the fractional third-terminal label: it must lie inside
the fixed carrier and is a unit flow. -/
def labelUpper (carrier : A → ℤ) (a : A) : ℤ :=
  min (carrier a) 1

/-- The fixed carrier has a nonempty real third-terminal labeling fiber. -/
def FractionallyLabelable
    (X : K3FractionalFlow tail head I)
    (carrier : A → ℤ) : Prop :=
  ∃ r : A → ℝ,
    RealBoxFlow tail head (labelLower X carrier) (labelUpper carrier)
      (fun v => endpointBalance I.source (I.terminal 2) 1 v) r

/-- A feasible real labeling of a fixed CAP-M1 carrier rounds to one stored
`s`--`t₃` path satisfying the exact carrier support and mid-arc coverage
conditions. -/
theorem fractionallyLabelable_to_carrierPath
    (X : K3FractionalFlow tail head I)
    (C : SimultaneousCappedCarrier X
      (absorbedSupply tail head I) 1 2)
    (hlabel : FractionallyLabelable X C.carrier) :
    ∃ P : DirectedPath tail head I.source (I.terminal 2),
      CarrierPathFeasible X P C.carrier := by
  classical
  obtain ⟨r, hrBounds, hrDiv⟩ := hlabel
  have hlowerNonneg : ∀ a, 0 ≤ labelLower X C.carrier a := by
    intro a
    unfold labelLower
    split_ifs
    · exact le_max_right _ _
    · exact le_rfl
  have hrNonneg : ∀ a, 0 ≤ r a := by
    intro a
    have hzero :
        (0 : ℝ) ≤ (labelLower X C.carrier a : ℝ) := by
      exact_mod_cast hlowerNonneg a
    exact hzero.trans (hrBounds a).1
  have hsum :
      ∑ v, endpointBalance I.source (I.terminal 2) 1 v = 0 := by
    have h :=
      sum_endpointBalance I.source (I.terminal 2) 1 (Finset.univ)
    simpa using h
  obtain ⟨z, hzLocal, hzDiv⟩ :=
    exists_integral_floor_ceil_flow tail head hrNonneg hrDiv hsum
  have hzBounds : ∀ a,
      labelLower X C.carrier a ≤ z a ∧
        z a ≤ labelUpper C.carrier a := by
    intro a
    have hlowerFloor :
        labelLower X C.carrier a ≤ ⌊r a⌋ :=
      Int.le_floor.mpr (hrBounds a).1
    have hceilUpper :
        ⌈r a⌉ ≤ labelUpper C.carrier a :=
      Int.ceil_le.mpr (hrBounds a).2
    exact ⟨hlowerFloor.trans (hzLocal a).1,
      (hzLocal a).2.trans hceilUpper⟩
  have hzNonneg : ∀ a, 0 ≤ z a :=
    fun a => (hlowerNonneg a).trans (hzBounds a).1
  obtain ⟨P, hzPath⟩ :=
    exists_directedPath_eq_integerUnitFlow tail head
      (I.terminal_ne_source 2) I.dag z hzNonneg hzDiv
  refine ⟨P, {
    nonneg := C.nonneg
    lower := C.lower
    path_le := ?_
    thin_cap := C.thin_cap
    mid_path_cap := ?_
    divergence := C.divergence }⟩
  · intro a
    rw [← hzPath a]
    exact (hzBounds a).2.trans (min_le_left _ _)
  · intro a hmid
    have hlower :
        max (C.carrier a - 1) 0 ≤ z a := by
      simpa [labelLower, hmid] using (hzBounds a).1
    rw [hzPath a] at hlower
    omega

omit [Fintype V] in
/-- A stored carrier path is itself a feasible point of the real labeling
fiber.  This is the converse direction of Q2-09b. -/
theorem carrierPath_to_fractionallyLabelable
    (X : K3FractionalFlow tail head I)
    (P : DirectedPath tail head I.source (I.terminal 2))
    (carrier : A → ℤ)
    (hpath : CarrierPathFeasible X P carrier) :
    FractionallyLabelable X carrier := by
  refine ⟨fun a => (P.flow a : ℝ), ?_, ?_⟩
  · intro a
    constructor
    · have hlower : labelLower X carrier a ≤ P.flow a := by
        unfold labelLower
        by_cases hmid : X.Mid a
        · rw [if_pos hmid]
          have hcap := hpath.mid_path_cap a hmid
          have hp := P.flow_nonneg a
          omega
        · rw [if_neg hmid]
          exact P.flow_nonneg a
      change (labelLower X carrier a : ℝ) ≤ (P.flow a : ℝ)
      exact_mod_cast hlower
    · have hupper : P.flow a ≤ labelUpper carrier a := by
        unfold labelUpper
        exact le_min (hpath.path_le a) (P.flow_le_one a)
      change (P.flow a : ℝ) ≤ (labelUpper carrier a : ℝ)
      exact_mod_cast hupper
  · intro v
    rw [P.real_div_flow (tail := tail) (head := head)]
    exact (endpointBalance_one_cast
      I.source (I.terminal 2) v).symm

/-- **Q2-09b.** For a fixed integral carrier satisfying the ordinary
absorbed lower, thin, mid, and divergence rows, fractional and path
labelability are equivalent. -/
theorem fractionallyLabelable_iff_exists_carrierPath
    (X : K3FractionalFlow tail head I)
    (C : SimultaneousCappedCarrier X
      (absorbedSupply tail head I) 1 2) :
    FractionallyLabelable X C.carrier ↔
      ∃ P : DirectedPath tail head I.source (I.terminal 2),
        CarrierPathFeasible X P C.carrier := by
  constructor
  · exact fractionallyLabelable_to_carrierPath X C
  · rintro ⟨P, hP⟩
    exact carrierPath_to_fractionallyLabelable X P C.carrier hP

end Msverify.K3.Q2.FixedCarrier

/-
# Foundation.lean — Q2-01--Q2-04

This module formalizes the complete pre-Q2 foundation in the regime
`m = q = 1`.

* Q2-01: exact change of variables from an absorbed carrier `ñ` and a
  designated `s`--`t₃` path `π` to the residual carrier `ν = ñ - 1_π`;
* Q2-02: the fixed-path Gale--Hoffman condition is exactly the relief
  inequality on every finite-cap cut;
* Q2-03: a positive-baseline finite-cap cut has an entering arc with
  positive hard lower count;
* Q2-04: the full graph-level finite-cap deficit bound, now connected to
  the fully formalized CAP-M1 cut theorem.

There are no axioms and no open placeholders in this file.  Nothing here
proves the simultaneous multi-cut path selection theorem Q2-09.
-/
import Msverify.K3.Core.DistinctThinExits
import Msverify.K3.Core.SimultaneousCaps

namespace Msverify.K3.Q2.Foundation

open Msverify
open K3Instance K3FractionalFlow

variable {V A : Type*} [Fintype V] [Fintype A]
variable [DecidableEq V] [DecidableEq A]
variable {tail head : A → V}
variable {I : K3Instance tail head}

/-! ## Definitions -/

/-- The exact regime in which Q2-01--Q2-04 are used. -/
def MQOne (I : K3Instance tail head) : Prop :=
  I.m = 1 ∧ I.q = 1

/-- Fixed-path residual lower bound
`max (ñ_lo(a) - 1_π(a)) 0`. -/
noncomputable def residualLower
    (X : K3FractionalFlow tail head I)
    (P : DirectedPath tail head I.source (I.terminal 2))
    (a : A) : ℤ :=
  max (X.undiscountedLower a - P.flow a) 0

/-- Fixed-path residual upper bound at `q=1`: `1-1_π` on thin arcs,
`1` on mid arcs, and `+∞` on fat arcs. -/
noncomputable def residualUpper
    (X : K3FractionalFlow tail head I)
    (P : DirectedPath tail head I.source (I.terminal 2))
    (a : A) : ExtendedUpper := by
  classical
  exact if X.Thin a then some (1 - P.flow a)
    else if X.Mid a then some 1 else none

/-- The original Q2 fixed-path carrier system at `q=1`.

The mid-arc inequality `ñ(a) ≤ 1 + 1_π(a)` is exactly the conjunction
of the CAP-M1 mid cap `ñ(a) ≤ 2` and the requirement that `π` traverse
every mid arc on which `ñ(a)=2`; see
`mid_path_cap_iff_cap_two_and_covers` below. -/
structure CarrierPathFeasible
    (X : K3FractionalFlow tail head I)
    (P : DirectedPath tail head I.source (I.terminal 2))
    (carrier : A → ℤ) : Prop where
  nonneg : ∀ a, 0 ≤ carrier a
  lower : ∀ a, X.undiscountedLower a ≤ carrier a
  path_le : ∀ a, P.flow a ≤ carrier a
  thin_cap : ∀ a, X.Thin a → carrier a ≤ 1
  mid_path_cap : ∀ a, X.Mid a → carrier a ≤ 1 + P.flow a
  divergence :
    ∀ v, div tail head carrier v = absorbedSupply tail head I v

/-- The transformed fixed-path `ν` system. -/
def ResidualFeasible
    (X : K3FractionalFlow tail head I)
    (P : DirectedPath tail head I.source (I.terminal 2))
    (nu : A → ℤ) : Prop :=
  ExtendedBoundedTransshipment tail head
    (residualLower X P) (residualUpper X P)
    (lowerSupply tail head I) nu

/-- A cut has only finite residual upper capacities: every exit is thin
or mid, equivalently no exit is fat. -/
def FiniteCap
    (X : K3FractionalFlow tail head I) (S : Finset V) : Prop :=
  ∀ a ∈ outCut tail head S, X.Thin a ∨ X.Mid a

/-- The thin/mid formulation of `FiniteCap` is exactly the load
formulation “every exit has load below `d₂`.” -/
theorem finiteCap_iff_no_fat_exit
    (X : K3FractionalFlow tail head I) (S : Finset V) :
    FiniteCap X S ↔
      ∀ a ∈ outCut tail head S, X.aggregate a < I.d2 := by
  constructor
  · intro h a ha
    rcases h a ha with hthin | hmid
    · exact hthin.trans_le I.d3_le_d2
    · exact hmid.2
  · intro h a ha
    by_cases hthin : X.Thin a
    · exact Or.inl hthin
    · right
      constructor
      · exact le_of_not_gt hthin
      · exact h a ha

/-- Baseline deficit before a path is fixed. -/
noncomputable def baselineDeficit
    (X : K3FractionalFlow tail head I) (S : Finset V) : ℤ :=
  (∑ v ∈ S, lowerSupply tail head I v) +
    (∑ a ∈ inCut tail head S, X.undiscountedLower a) -
    ((thinExits X S).card : ℤ) -
    ((midExits X S).card : ℤ)

/-- Number of lower-bound-carrying entries of `S` used by `P`.
Because a stored directed path is simple, every summand is zero or one. -/
noncomputable def usableEntryCount
    (X : K3FractionalFlow tail head I)
    (P : DirectedPath tail head I.source (I.terminal 2))
    (S : Finset V) : ℤ :=
  ∑ a ∈ inCut tail head S,
    if 1 ≤ X.undiscountedLower a then P.flow a else 0

/-- Contribution of one arc to the thin path-exit count. -/
noncomputable def thinPathExitIndicator
    (X : K3FractionalFlow tail head I)
    (P : DirectedPath tail head I.source (I.terminal 2))
    (a : A) : ℤ := by
  classical
  exact if X.Thin a then P.flow a else 0

/-- Number of thin exits of `S` used by `P`. -/
noncomputable def thinPathExitCount
    (X : K3FractionalFlow tail head I)
    (P : DirectedPath tail head I.source (I.terminal 2))
    (S : Finset V) : ℤ :=
  ∑ a ∈ outCut tail head S,
    thinPathExitIndicator X P a

/-- Net relief supplied by `P` to `S`. -/
noncomputable def relief
    (X : K3FractionalFlow tail head I)
    (P : DirectedPath tail head I.source (I.terminal 2))
    (S : Finset V) : ℤ :=
  usableEntryCount X P S - thinPathExitCount X P S

/-! ## Exact linearization used by Q2-09 research -/

/-- At `q=1`, the original lower-window inequality is exactly the
conjunction of two linear inequalities.  This is an equivalence, not a
relaxation; it is the graph-level form used by the direct three-path
falsifier. -/
theorem lower_window_iff_two_linear
    (X : K3FractionalFlow tail head I)
    (hq : I.q = 1) (a : A) (n : ℤ) :
    X.roundedAggregate a + X.lowerWindow a - I.c ≤
        I.c * (n : ℝ) ↔
      X.roundedAggregate a - I.c ≤ I.c * (n : ℝ) ∧
      X.aggregate a - I.rho1 - I.c ≤ I.c * (n : ℝ) := by
  rw [X.rounded_add_lower_eq_max_of_q_one hq]
  constructor
  · intro h
    constructor
    · have hleft :
          X.roundedAggregate a ≤
            max (X.roundedAggregate a)
              (X.aggregate a - I.rho1) :=
        le_max_left _ _
      linarith
    · have hright :
          X.aggregate a - I.rho1 ≤
            max (X.roundedAggregate a)
              (X.aggregate a - I.rho1) :=
        le_max_right _ _
      linarith
  · rintro ⟨hrounded, htotal⟩
    have hmax :
        max (X.roundedAggregate a)
            (X.aggregate a - I.rho1) ≤
          I.c * (n : ℝ) + I.c := by
      apply max_le
      · linarith
      · linarith
    linarith

/-! ## Q2-01: exact `(ν,π)` change of variables -/

omit [Fintype V] in
/-- On mid arcs, the path-dependent cap is exactly “CAP-M1 cap two and
the path covers every carrier-two arc.” -/
theorem mid_path_cap_iff_cap_two_and_covers
    (X : K3FractionalFlow tail head I)
    (P : DirectedPath tail head I.source (I.terminal 2))
    (carrier : A → ℤ) :
    (∀ a, X.Mid a → carrier a ≤ 1 + P.flow a) ↔
      (∀ a, X.Mid a → carrier a ≤ 2) ∧
      (∀ a, X.Mid a → carrier a = 2 → P.flow a = 1) := by
  constructor
  · intro h
    constructor
    · intro a ha
      have hp := P.flow_le_one a
      have hc := h a ha
      omega
    · intro a ha hc
      have hp0 := P.flow_nonneg a
      have hp1 := P.flow_le_one a
      have hcap := h a ha
      omega
  · rintro ⟨hcap, hcover⟩ a ha
    rcases P.flow_eq_zero_or_one a with hp | hp
    · have hc := hcap a ha
      by_cases hle : carrier a ≤ 1
      · omega
      · have heq : carrier a = 2 := by omega
        have := hcover a ha heq
        omega
    · have hc := hcap a ha
      omega

/-- Q2-01, forward direction: subtracting the path from a feasible
absorbed carrier gives exactly a feasible residual carrier. -/
theorem carrierPath_to_residual
    (X : K3FractionalFlow tail head I)
    (P : DirectedPath tail head I.source (I.terminal 2))
    (carrier : A → ℤ)
    (h : CarrierPathFeasible X P carrier) :
    ResidualFeasible X P (subtractPath tail head carrier P) := by
  constructor
  · intro a
    constructor
    · unfold subtractPath
      unfold residualLower
      apply max_le
      · have := h.lower a
        omega
      · have := h.path_le a
        omega
    · intro u hu
      by_cases ht : X.Thin a
      · simp [residualUpper, ht] at hu
        subst u
        unfold subtractPath
        have := h.thin_cap a ht
        omega
      · by_cases hm : X.Mid a
        · simp [residualUpper, ht, hm] at hu
          subst u
          unfold subtractPath
          have := h.mid_path_cap a hm
          omega
        · simp [residualUpper, ht, hm] at hu
  · intro v
    rw [div_subtractPath, h.divergence v,
      absorbedSupply_sub_third]

/-- Q2-01, reverse direction: adding the path to a residual carrier gives
exactly a feasible absorbed carrier with the required coverage cap. -/
theorem residual_to_carrierPath
    (X : K3FractionalFlow tail head I)
    (P : DirectedPath tail head I.source (I.terminal 2))
    (nu : A → ℤ)
    (h : ResidualFeasible X P nu) :
    CarrierPathFeasible X P (fun a => nu a + P.flow a) := by
  refine {
    nonneg := ?_
    lower := ?_
    path_le := ?_
    thin_cap := ?_
    mid_path_cap := ?_
    divergence := ?_ }
  · intro a
    have hresidualNonneg : 0 ≤ residualLower X P a := by
      unfold residualLower
      exact le_max_right _ _
    have hnu := hresidualNonneg.trans (h.1 a).1
    have hp := P.flow_nonneg a
    omega
  · intro a
    have hlower := (h.1 a).1
    have hmax : X.undiscountedLower a - P.flow a ≤
        residualLower X P a := by
      unfold residualLower
      exact le_max_left _ _
    omega
  · intro a
    have hresidualNonneg : 0 ≤ residualLower X P a := by
      unfold residualLower
      exact le_max_right _ _
    have hnu := hresidualNonneg.trans (h.1 a).1
    omega
  · intro a ht
    have hu :
        residualUpper X P a = some (1 - P.flow a) := by
      simp [residualUpper, ht]
    have hcap := (h.1 a).2 (1 - P.flow a) hu
    omega
  · intro a hm
    have ht : ¬X.Thin a :=
      fun hthin => thin_not_mid X a hthin hm
    have hu : residualUpper X P a = some 1 := by
      simp [residualUpper, ht, hm]
    have hcap := (h.1 a).2 1 hu
    omega
  · intro v
    rw [div_pointwise_add, h.2 v, P.div_flow]
    have hs := absorbedSupply_sub_third
      (tail := tail) (head := head) (I := I) v
    omega

omit [Fintype V] [Fintype A] [DecidableEq V] in
/-- Subtracting and then re-adding the path is literal pointwise
identity. -/
theorem add_subtracted_path
    (carrier : A → ℤ)
    (P : DirectedPath tail head I.source (I.terminal 2)) :
    (fun a => subtractPath tail head carrier P a + P.flow a) =
      carrier := by
  funext a
  unfold subtractPath
  omega

omit [Fintype V] [Fintype A] [DecidableEq V] in
/-- Adding and then subtracting the path is literal pointwise identity. -/
theorem subtract_added_path
    (nu : A → ℤ)
    (P : DirectedPath tail head I.source (I.terminal 2)) :
    subtractPath tail head (fun a => nu a + P.flow a) P = nu := by
  funext a
  simp [subtractPath]

/-- Q2-01, fixed-path existential equivalence. -/
theorem carrierPath_exists_iff_residual_exists
    (X : K3FractionalFlow tail head I)
    (P : DirectedPath tail head I.source (I.terminal 2)) :
    (∃ carrier, CarrierPathFeasible X P carrier) ↔
      ∃ nu, ResidualFeasible X P nu := by
  constructor
  · rintro ⟨carrier, hcarrier⟩
    exact ⟨subtractPath tail head carrier P,
      carrierPath_to_residual X P carrier hcarrier⟩
  · rintro ⟨nu, hnu⟩
    exact ⟨fun a => nu a + P.flow a,
      residual_to_carrierPath X P nu hnu⟩

/-! ## Q2-02: fixed-path relief calculus -/

/-- Every fixed path gives compatible transformed lower and upper bounds.
The important local facts are already graph-level Lean theorems:
`ñ_lo=0` on thin arcs and `ñ_lo≤1` on mid arcs. -/
theorem residualBoundsValid
    (X : K3FractionalFlow tail head I)
    (hdec : ∀ i,
      PathDecomposition tail head I.source (I.terminal i)
        (I.demand i) (X.commodity i))
    (P : DirectedPath tail head I.source (I.terminal 2)) :
    ExtendedBoundsValid (residualLower X P) (residualUpper X P) := by
  classical
  intro a
  constructor
  · unfold residualLower
    exact le_max_right _ _
  · intro u hu
    by_cases ht : X.Thin a
    · have hzero :=
        (k3_window_certificate X hdec).thin_lower_zero a ht
      simp [residualUpper, ht] at hu
      subst u
      rcases P.flow_eq_zero_or_one a with hp | hp <;>
        simp [residualLower, hzero, hp]
    · by_cases hm : X.Mid a
      · have hlower :=
          X.undiscountedLower_le_one_of_mid hdec a hm
        have hnonneg := X.undiscountedLower_nonneg a
        simp [residualUpper, ht, hm] at hu
        subst u
        rcases P.flow_eq_zero_or_one a with hp | hp <;>
          simp [residualLower, hp] <;> omega
      · simp [residualUpper, ht, hm] at hu

/-- Pointwise lower-bound relief identity. -/
theorem residualLower_eq_lower_sub_entry
    (X : K3FractionalFlow tail head I)
    (P : DirectedPath tail head I.source (I.terminal 2))
    (a : A) :
    residualLower X P a =
      X.undiscountedLower a -
        (if 1 ≤ X.undiscountedLower a then P.flow a else 0) := by
  have hnonneg := X.undiscountedLower_nonneg a
  rcases P.flow_eq_zero_or_one a with hp | hp
  · simp [residualLower, hp, max_eq_left hnonneg]
  · by_cases hlower : 1 ≤ X.undiscountedLower a
    · simp [residualLower, hp, hlower]
    · have hzero : X.undiscountedLower a = 0 := by omega
      simp [residualLower, hp, hzero]

/-- Summed lower-bound relief identity on the entering cut. -/
theorem residualLower_inCut_sum
    (X : K3FractionalFlow tail head I)
    (P : DirectedPath tail head I.source (I.terminal 2))
    (S : Finset V) :
    (∑ a ∈ inCut tail head S, residualLower X P a) =
      (∑ a ∈ inCut tail head S, X.undiscountedLower a) -
        usableEntryCount X P S := by
  classical
  calc
    (∑ a ∈ inCut tail head S, residualLower X P a) =
        ∑ a ∈ inCut tail head S,
          (X.undiscountedLower a -
            if 1 ≤ X.undiscountedLower a then P.flow a else 0) := by
      apply Finset.sum_congr rfl
      intro a _
      exact residualLower_eq_lower_sub_entry X P a
    _ = (∑ a ∈ inCut tail head S, X.undiscountedLower a) -
        usableEntryCount X P S := by
      rw [Finset.sum_sub_distrib]
      rfl

omit [Fintype V] in
/-- On a finite-cap exit the transformed upper value is one, minus one
exactly when the path uses a thin exit. -/
theorem residualUpper_getD_of_finite
    (X : K3FractionalFlow tail head I)
    (P : DirectedPath tail head I.source (I.terminal 2))
    (a : A) (hfinite : X.Thin a ∨ X.Mid a) :
    (residualUpper X P a).getD 0 =
      1 - thinPathExitIndicator X P a := by
  classical
  by_cases ht : X.Thin a
  · simp [residualUpper, thinPathExitIndicator, ht]
  · have hm : X.Mid a := hfinite.resolve_left ht
    simp [residualUpper, thinPathExitIndicator, ht, hm]

/-- Exact transformed upper-capacity sum on a finite-cap cut. -/
theorem residualUpper_outCut_sum
    (X : K3FractionalFlow tail head I)
    (P : DirectedPath tail head I.source (I.terminal 2))
    (S : Finset V) (hfinite : FiniteCap X S) :
    (∑ a ∈ outCut tail head S, (residualUpper X P a).getD 0) =
      ((thinExits X S).card : ℤ) +
        ((midExits X S).card : ℤ) -
        thinPathExitCount X P S := by
  classical
  have hpartition :=
    thinExits_union_midExits X S hfinite
  have hcardNat :
      (thinExits X S).card + (midExits X S).card =
        (outCut tail head S).card := by
    rw [← Finset.card_union_of_disjoint
        (thinExits_disjoint_midExits X S),
      hpartition]
  have hcard :
      ((thinExits X S).card : ℤ) +
          ((midExits X S).card : ℤ) =
        ((outCut tail head S).card : ℤ) := by
    exact_mod_cast hcardNat
  calc
    (∑ a ∈ outCut tail head S, (residualUpper X P a).getD 0) =
        ∑ a ∈ outCut tail head S,
          ((1 : ℤ) - thinPathExitIndicator X P a) := by
      apply Finset.sum_congr rfl
      intro a ha
      exact residualUpper_getD_of_finite X P a (hfinite a ha)
    _ = (∑ _a ∈ outCut tail head S, (1 : ℤ)) -
        thinPathExitCount X P S := by
      rw [Finset.sum_sub_distrib]
      rfl
    _ = ((outCut tail head S).card : ℤ) -
        thinPathExitCount X P S := by simp
    _ = ((thinExits X S).card : ℤ) +
        ((midExits X S).card : ℤ) -
        thinPathExitCount X P S := by omega

/-- Q2-02, per-cut form: the fixed-path Hoffman inequality is literally
the baseline-deficit-versus-relief inequality. -/
theorem fixedCut_hoffman_iff_relief
    (X : K3FractionalFlow tail head I)
    (P : DirectedPath tail head I.source (I.terminal 2))
    (S : Finset V) (hfinite : FiniteCap X S) :
    ((∑ v ∈ S, lowerSupply tail head I v) ≤
        (∑ a ∈ outCut tail head S,
          (residualUpper X P a).getD 0) -
        ∑ a ∈ inCut tail head S, residualLower X P a) ↔
      baselineDeficit X S ≤ relief X P S := by
  rw [residualUpper_outCut_sum X P S hfinite,
    residualLower_inCut_sum X P S]
  unfold baselineDeficit relief
  omega

omit [Fintype V] in
/-- Infinite transformed upper capacity is exactly “neither thin nor
mid.” -/
theorem residualUpper_eq_none_iff
    (X : K3FractionalFlow tail head I)
    (P : DirectedPath tail head I.source (I.terminal 2))
    (a : A) :
    residualUpper X P a = none ↔ ¬X.Thin a ∧ ¬X.Mid a := by
  classical
  by_cases ht : X.Thin a
  · simp [residualUpper, ht]
  · by_cases hm : X.Mid a <;> simp [residualUpper, ht, hm]

/-- Q2-02, all-cut form: the extended Hoffman condition is exactly the
relief inequality on every finite-cap cut. -/
theorem hoffman_iff_all_finite_relief
    (X : K3FractionalFlow tail head I)
    (P : DirectedPath tail head I.source (I.terminal 2)) :
    ExtendedHoffmanCutCondition tail head
        (residualLower X P) (residualUpper X P)
        (lowerSupply tail head I) ↔
      ∀ S : Finset V, FiniteCap X S →
        baselineDeficit X S ≤ relief X P S := by
  classical
  constructor
  · intro hcut S hfinite
    rcases hcut S with hinfinite | hfiniteCut
    · obtain ⟨a, ha, hnone⟩ := hinfinite
      have hclass := hfinite a ha
      have hnotClass :=
        (residualUpper_eq_none_iff X P a).mp hnone
      exact (hclass.elim hnotClass.1 hnotClass.2).elim
    · exact
        (fixedCut_hoffman_iff_relief X P S hfinite).mp hfiniteCut
  · intro hrelief S
    by_cases hfinite : FiniteCap X S
    · right
      exact (fixedCut_hoffman_iff_relief X P S hfinite).mpr
        (hrelief S hfinite)
    · left
      unfold FiniteCap at hfinite
      push Not at hfinite
      obtain ⟨a, ha, ht, hm⟩ := hfinite
      exact ⟨a, ha,
        (residualUpper_eq_none_iff X P a).mpr ⟨ht, hm⟩⟩

/-- Q2-02, exact fixed-path feasibility theorem. -/
theorem residual_exists_iff_all_finite_relief
    (X : K3FractionalFlow tail head I)
    (hdec : ∀ i,
      PathDecomposition tail head I.source (I.terminal i)
        (I.demand i) (X.commodity i))
    (P : DirectedPath tail head I.source (I.terminal 2)) :
    (∃ nu, ResidualFeasible X P nu) ↔
      ∀ S : Finset V, FiniteCap X S →
        baselineDeficit X S ≤ relief X P S := by
  have htrans :=
    extendedBoundedTransshipment_iff_cut tail head
      (residualBoundsValid X hdec P)
      (lowerSupply_sum_zero
        (tail := tail) (head := head) (I := I))
  exact htrans.trans (hoffman_iff_all_finite_relief X P)

/-- Q2-01 + Q2-02, the exact global reformulation in the `m=q=1`
regime.  This theorem does not assert that the displayed path exists. -/
theorem pc2_iff_exists_relief_path
    (X : K3FractionalFlow tail head I)
    (hdec : ∀ i,
      PathDecomposition tail head I.source (I.terminal i)
        (I.demand i) (X.commodity i)) :
    (MQOne I ∧
      ∃ P : DirectedPath tail head I.source (I.terminal 2),
        ∃ carrier, CarrierPathFeasible X P carrier) ↔
    (MQOne I ∧
      ∃ P : DirectedPath tail head I.source (I.terminal 2),
        ∀ S : Finset V, FiniteCap X S →
          baselineDeficit X S ≤ relief X P S) := by
  constructor
  · rintro ⟨hregime, P, carrier, hcarrier⟩
    have hnu :=
      (carrierPath_exists_iff_residual_exists X P).mp
        ⟨carrier, hcarrier⟩
    exact ⟨hregime, P,
      (residual_exists_iff_all_finite_relief X hdec P).mp hnu⟩
  · rintro ⟨hregime, P, hrelief⟩
    have hnu :=
      (residual_exists_iff_all_finite_relief X hdec P).mpr hrelief
    obtain ⟨carrier, hcarrier⟩ :=
      (carrierPath_exists_iff_residual_exists X P).mpr hnu
    exact ⟨hregime, P, carrier, hcarrier⟩

/-! ## Q2-03: every positive-baseline finite-cap cut has a lower-positive entry -/

/-- A source-containing set with any terminal outside has a nonempty
outgoing cut. -/
theorem outCut_nonempty_of_terminal_outside
    (X : K3FractionalFlow tail head I)
    (S : Finset V)
    (hs : I.source ∈ S)
    (i : Commodity3) (ht : I.terminal i ∉ S) :
    (outCut tail head S).Nonempty := by
  have hmass := X.outsideDemand_le_outCut_sum S hs
  have hdemand :
      I.demand i ≤ outsideDemand I S := by
    let f : Commodity3 → ℝ :=
      fun j => if I.terminal j ∉ S then I.demand j else 0
    have hnonneg : ∀ j, 0 ≤ f j := by
      intro j
      by_cases hj : I.terminal j ∈ S
      · simp [f, hj]
      · simp [f, hj, (I.demand_pos j).le]
    have hsingle :=
      Finset.single_le_sum
        (fun j _ => hnonneg j) (Finset.mem_univ i)
    simpa [outsideDemand, f, ht] using hsingle
  have hpositive : 0 < outsideDemand I S :=
    (I.demand_pos i).trans_le hdemand
  by_contra hnot
  have hempty :
      outCut tail head S = ∅ :=
    Finset.not_nonempty_iff_eq_empty.mp hnot
  rw [hempty] at hmass
  simp at hmass
  linarith

/-- A finite-cap source-containing cut cannot have at most one exit when
both the first and second terminals are outside. -/
theorem not_card_le_one_of_first_two_outside
    (X : K3FractionalFlow tail head I)
    (S : Finset V)
    (hs : I.source ∈ S)
    (ht1 : I.terminal 0 ∉ S)
    (ht2 : I.terminal 1 ∉ S)
    (hfinite : FiniteCap X S) :
    ¬(outCut tail head S).card ≤ 1 := by
  intro hcard
  have hout :=
    outCut_nonempty_of_terminal_outside X S hs 0 ht1
  have hcardOne : (outCut tail head S).card = 1 := by
    have hpos := Finset.card_pos.mpr hout
    omega
  obtain ⟨exit, hexit⟩ := Finset.card_eq_one.mp hcardOne
  have hmass :=
    outsideDemand_le_uniqueExit X S exit hexit hs
  have houtside :
      I.d2 < outsideDemand I S := by
    change I.demand 1 < outsideDemand I S
    unfold outsideDemand
    rw [Fin.sum_univ_three]
    by_cases ht3 : I.terminal 2 ∈ S
    · simp [ht1, ht2, ht3]
      exact I.demand_pos 0
    · simp [ht1, ht2, ht3]
      nlinarith [I.demand_pos 0, I.demand_pos 2]
  have hexitMem : exit ∈ outCut tail head S := by
    rw [hexit]
    simp
  have hexitFinite := hfinite exit hexitMem
  have hload : X.aggregate exit < I.d2 := by
    rcases hexitFinite with hthin | hmid
    · exact hthin.trans_le I.d3_le_d2
    · exact hmid.2
  linarith

/-- Exact source/terminal-placement arithmetic behind Q2-03.  Terminal
three is included explicitly even though the residual supply does not
depend on its placement. -/
theorem no_entry_bad_placement_table
    (sourceIn terminal1In terminal2In terminal3In exits : ℤ)
    (hs : sourceIn = 0 ∨ sourceIn = 1)
    (ht1 : terminal1In = 0 ∨ terminal1In = 1)
    (ht2 : terminal2In = 0 ∨ terminal2In = 1)
    (ht3 : terminal3In = 0 ∨ terminal3In = 1)
    (hexits : 0 ≤ exits)
    (hbad :
      0 < 2 * sourceIn - terminal1In - terminal2In - exits) :
    (sourceIn = 1 ∧ terminal1In = 0 ∧ terminal2In = 0 ∧
        exits ≤ 1) ∨
      (sourceIn = 1 ∧ terminal1In = 1 ∧ terminal2In = 0 ∧
        exits = 0) ∨
      (sourceIn = 1 ∧ terminal1In = 0 ∧ terminal2In = 1 ∧
        exits = 0) := by
  rcases hs with hs | hs <;>
    rcases ht1 with ht1 | ht1 <;>
    rcases ht2 with ht2 | ht2 <;>
    rcases ht3 with ht3 | ht3 <;> omega

/-- **Q2-03.** Every positive-baseline finite-cap cut has an entering arc
with positive hard lower count.  The proof exhausts both source
placements and all eight terminal placements. -/
theorem bad_finiteCap_has_positive_lower_entry
    (X : K3FractionalFlow tail head I)
    (hregime : MQOne I)
    (S : Finset V)
    (hfinite : FiniteCap X S)
    (hbad : 0 < baselineDeficit X S) :
    ∃ a ∈ inCut tail head S, 1 ≤ X.undiscountedLower a := by
  classical
  by_contra hnone
  push Not at hnone
  have hentryZero :
      ∀ a ∈ inCut tail head S, X.undiscountedLower a = 0 := by
    intro a ha
    have hnonneg := X.undiscountedLower_nonneg a
    have hnotPos := hnone a ha
    omega
  have hlowerZero :
      (∑ a ∈ inCut tail head S, X.undiscountedLower a) = 0 := by
    apply Finset.sum_eq_zero
    intro a ha
    exact hentryZero a ha
  have hpartition :=
    thinExits_union_midExits X S hfinite
  have hcardNat :
      (thinExits X S).card + (midExits X S).card =
        (outCut tail head S).card := by
    rw [← Finset.card_union_of_disjoint
        (thinExits_disjoint_midExits X S),
      hpartition]
  have hcard :
      ((thinExits X S).card : ℤ) +
          ((midExits X S).card : ℤ) =
        ((outCut tail head S).card : ℤ) := by
    exact_mod_cast hcardNat
  have hsupply := lowerSupply_sum
    (tail := tail) (head := head) (I := I) S
  have hq : I.q = 1 := hregime.2
  have hdeficitEq :
      baselineDeficit X S =
        2 * (if I.source ∈ S then 1 else 0) -
        (if I.terminal 0 ∈ S then 1 else 0) -
        (if I.terminal 1 ∈ S then 1 else 0) -
        ((outCut tail head S).card : ℤ) := by
    unfold baselineDeficit
    rw [hlowerZero, hsupply, hq, ← hcard]
    norm_num
    ring
  have hbadPlacement :
      0 <
        2 * (if I.source ∈ S then 1 else 0) -
        (if I.terminal 0 ∈ S then 1 else 0) -
        (if I.terminal 1 ∈ S then 1 else 0) -
        ((outCut tail head S).card : ℤ) := by
    rwa [hdeficitEq] at hbad
  have hplacement :=
    no_entry_bad_placement_table
      (if I.source ∈ S then 1 else 0)
      (if I.terminal 0 ∈ S then 1 else 0)
      (if I.terminal 1 ∈ S then 1 else 0)
      (if I.terminal 2 ∈ S then 1 else 0)
      ((outCut tail head S).card : ℤ)
      (by split_ifs <;> omega)
      (by split_ifs <;> omega)
      (by split_ifs <;> omega)
      (by split_ifs <;> omega)
      (by positivity)
      hbadPlacement
  rcases hplacement with htwoOutside | honeInside | honeInside
  · have hs : I.source ∈ S := by
      by_contra hs
      simp [hs] at htwoOutside
    have ht1 : I.terminal 0 ∉ S := by
      by_contra ht
      simp [ht] at htwoOutside
    have ht2 : I.terminal 1 ∉ S := by
      by_contra ht
      simp [ht] at htwoOutside
    have hcardLe :
        (outCut tail head S).card ≤ 1 := by
      exact_mod_cast htwoOutside.2.2.2
    exact
      (not_card_le_one_of_first_two_outside
        X S hs ht1 ht2 hfinite hcardLe).elim
  · have hs : I.source ∈ S := by
      by_contra hs
      simp [hs] at honeInside
    have ht2 : I.terminal 1 ∉ S := by
      by_contra ht
      simp [ht] at honeInside
    have hcardZero :
        (outCut tail head S).card = 0 := by
      exact_mod_cast honeInside.2.2.2
    have hout := outCut_nonempty_of_terminal_outside X S hs 1 ht2
    rw [Finset.card_eq_zero.mp hcardZero] at hout
    exact (Finset.not_nonempty_empty hout).elim
  · have hs : I.source ∈ S := by
      by_contra hs
      simp [hs] at honeInside
    have ht1 : I.terminal 0 ∉ S := by
      by_contra ht
      simp [ht] at honeInside
    have hcardZero :
        (outCut tail head S).card = 0 := by
      exact_mod_cast honeInside.2.2.2
    have hout := outCut_nonempty_of_terminal_outside X S hs 0 ht1
    rw [Finset.card_eq_zero.mp hcardZero] at hout
    exact (Finset.not_nonempty_empty hout).elim

/-! ## Q2-04: full graph-level finite-cap deficit bound -/

/-- Exact relation between the residual and absorbed supplies on a cut. -/
theorem lowerSupply_sum_eq_absorbed
    (S : Finset V) :
    (∑ v ∈ S, lowerSupply tail head I v) =
      (∑ v ∈ S, absorbedSupply tail head I v) -
        (if I.source ∈ S then 1 else 0) +
        (if I.terminal 2 ∈ S then 1 else 0) := by
  rw [lowerSupply_sum, absorbedSupply_sum]
  split_ifs <;> ring

/-- **Q2-04, full graph-level theorem.** Every finite-cap cut in the
`m=q=1` regime satisfies
`v₀(S) ≤ k_m(S) + 1[t₃∈S] - 1[s∈S]`. -/
theorem finiteCap_deficit_bound_graph
    (X : K3FractionalFlow tail head I)
    (hdec : ∀ i,
      PathDecomposition tail head I.source (I.terminal i)
        (I.demand i) (X.commodity i))
    (hregime : MQOne I)
    (S : Finset V)
    (hfinite : FiniteCap X S) :
    baselineDeficit X S ≤
      ((midExits X S).card : ℤ) +
        (if I.terminal 2 ∈ S then 1 else 0) -
        (if I.source ∈ S then 1 else 0) := by
  have hcut :=
    capM1_cut X hdec hregime.1 S
  have hfiniteCut :
      (∑ v ∈ S, absorbedSupply tail head I v) ≤
        (∑ a ∈ outCut tail head S,
          (simultaneousCapUpper X 1 (I.q + 1) a).getD 0) -
        ∑ a ∈ inCut tail head S, X.undiscountedLower a := by
    rcases hcut with hinfinite | hfiniteCut
    · obtain ⟨a, ha, hnone⟩ := hinfinite
      rcases hfinite a ha with ht | hm
      · simp [simultaneousCapUpper, ht] at hnone
      · have hnotThin : ¬X.Thin a :=
          fun hthin => thin_not_mid X a hthin hm
        simp [simultaneousCapUpper, hnotThin, hm] at hnone
    · exact hfiniteCut
  rw [simultaneousCapUpper_sum X 1 (I.q + 1) S hfinite]
    at hfiniteCut
  rw [hregime.2] at hfiniteCut
  norm_num at hfiniteCut
  have hsupply :=
    lowerSupply_sum_eq_absorbed
      (tail := tail) (head := head) (I := I) S
  unfold baselineDeficit
  omega

end Msverify.K3.Q2.Foundation

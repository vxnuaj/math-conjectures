/-
# SingleCap.lean — Stage 3 / K03--K04 and K06a

The master single-cap theorem is stated only for a compatible finite upper
bound.  This repairs the historical omission of
`discountedLower P capArc ≤ κ`: without it, the lower/upper box is invalid
and Gale--Hoffman cannot be invoked.

The file derives the violating cut from actual infeasibility, proves the
weak master inequality, proves its strict form when positive entering lower
mass is present, and closes the `m ≥ 2` thin-cap theorem.
-/
import Msverify.K3.Core.SubtractionAndTightSafety

namespace Msverify

variable {V A : Type*} [Fintype V] [Fintype A]
variable [DecidableEq V] [DecidableEq A]
variable {tail head : A → V}
variable {I : K3Instance tail head}

/-- Optional upper bounds for one capped arc. -/
def singleCapUpper (capArc : A) (κ : ℤ) : A → ExtendedUpper :=
  fun a => if a = capArc then some κ else none

/-- Exact feasibility predicate for the capped discounted lower system. -/
def SingleCapFeasible
    (X : K3FractionalFlow tail head I)
    (P : DirectedPath tail head I.source (I.terminal 2))
    (capArc : A) (κ : ℤ) : Prop :=
  ∃ n : A → ℤ,
    (∀ a, X.discountedLower P a ≤ n a) ∧
    n capArc ≤ κ ∧
    ∀ v, div tail head n v = lowerSupply tail head I v

theorem K3FractionalFlow.discountedLower_nonneg
    (X : K3FractionalFlow tail head I)
    (P : DirectedPath tail head I.source (I.terminal 2))
    (a : A) :
    0 ≤ X.discountedLower P a := by
  unfold K3FractionalFlow.discountedLower
  exact Int.ceil_nonneg
    (div_nonneg (le_max_left 0 _) I.e2_pos.le)

/-- The upper carrier count associated with the discounted load `β`.
This is the count used by the split-cap theorem, and is deliberately
distinct from the undiscounted count `undiscountedUpper`. -/
noncomputable def K3FractionalFlow.discountedUpper
    (X : K3FractionalFlow tail head I)
    (P : DirectedPath tail head I.source (I.terminal 2))
    (a : A) : ℤ :=
  max
    ⌊(X.discountedLoad P a + I.c - X.upperWindow a) / I.c⌋ 0

/-- The strict overflow inequality used in K06.  It is strict in both the
positive-floor branch and the branch where the nonnegative truncation is
active. -/
theorem K3FractionalFlow.discountedLoad_lt_discountedUpper
    (X : K3FractionalFlow tail head I)
    (P : DirectedPath tail head I.source (I.terminal 2))
    (a : A) :
    X.discountedLoad P a <
      I.c * (X.discountedUpper P a : ℝ) + X.upperWindow a := by
  unfold K3FractionalFlow.discountedUpper
  let z : ℝ :=
    (X.discountedLoad P a + I.c - X.upperWindow a) / I.c
  change
    X.discountedLoad P a <
      I.c * (max ⌊z⌋ 0 : ℤ) + X.upperWindow a
  by_cases hfloor : ⌊z⌋ ≤ (0 : ℤ)
  · rw [max_eq_right hfloor]
    norm_num
    have hz : z < (1 : ℝ) := by
      have := (Int.floor_le_iff).mp hfloor
      norm_num at this ⊢
      exact this
    have hnum : X.discountedLoad P a + I.c - X.upperWindow a < I.c := by
      apply (div_lt_one I.e2_pos).mp
      simpa [z, K3Instance.c] using hz
    linarith
  · have hfloorNonneg : (0 : ℤ) ≤ ⌊z⌋ := by omega
    rw [max_eq_left hfloorNonneg]
    have hz : z < (⌊z⌋ : ℝ) + 1 :=
      Int.lt_floor_add_one z
    have hnum :
        X.discountedLoad P a + I.c - X.upperWindow a <
          ((⌊z⌋ : ℝ) + 1) * I.c := by
      apply (div_lt_iff₀ I.e2_pos).mp
      simpa [z, K3Instance.c] using hz
    nlinarith

/-- Data of the finite Hoffman obstruction to one compatible cap. -/
structure SingleCapWitness
    (X : K3FractionalFlow tail head I)
    (P : DirectedPath tail head I.source (I.terminal 2))
    (capArc : A) (κ : ℤ) where
  set : Finset V
  unique_exit : outCut tail head set = {capArc}
  integer_violation :
    κ + 1 ≤
      (∑ v ∈ set, lowerSupply tail head I v) +
        ∑ a ∈ inCut tail head set, X.discountedLower P a

/-- A compatible single cap has valid extended bounds. -/
theorem singleCap_boundsValid
    (X : K3FractionalFlow tail head I)
    (P : DirectedPath tail head I.source (I.terminal 2))
    (capArc : A) (κ : ℤ)
    (hcompatible : X.discountedLower P capArc ≤ κ) :
    ExtendedBoundsValid (X.discountedLower P)
      (singleCapUpper capArc κ) := by
  intro a
  refine ⟨X.discountedLower_nonneg P a, ?_⟩
  intro u hu
  unfold singleCapUpper at hu
  by_cases ha : a = capArc
  · subst a
    simp at hu
    subst u
    exact hcompatible
  · simp [ha] at hu

/-- The extended transshipment encoding is exactly `SingleCapFeasible`. -/
theorem exists_extendedSingleCap_iff
    (X : K3FractionalFlow tail head I)
    (P : DirectedPath tail head I.source (I.terminal 2))
    (capArc : A) (κ : ℤ) :
    (∃ n : A → ℤ,
      ExtendedBoundedTransshipment tail head
        (X.discountedLower P) (singleCapUpper capArc κ)
        (lowerSupply tail head I) n) ↔
      SingleCapFeasible X P capArc κ := by
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, fun a => (hn.1 a).1, ?_, hn.2⟩
    exact (hn.1 capArc).2 κ (by simp [singleCapUpper])
  · rintro ⟨n, hlower, hcap, hdiv⟩
    refine ⟨n, ?_, hdiv⟩
    intro a
    refine ⟨hlower a, ?_⟩
    intro u hu
    unfold singleCapUpper at hu
    by_cases ha : a = capArc
    · subst a
      simp at hu
      subst u
      exact hcap
    · simp [ha] at hu

/-- **K03, obstruction clause.**  Actual infeasibility of a compatible cap
produces a unique-exit cut with the integer violation used by the master
inequality. -/
theorem exists_singleCapWitness_of_infeasible
    (X : K3FractionalFlow tail head I)
    (hdec : ∀ i,
      PathDecomposition tail head I.source (I.terminal i)
        (I.demand i) (X.commodity i))
    (hm : (2 : ℤ) ≤ I.m)
    (P : DirectedPath tail head I.source (I.terminal 2))
    (capArc : A) (κ : ℤ)
    (hcompatible : X.discountedLower P capArc ≤ κ)
    (hinfeasible : ¬ SingleCapFeasible X P capArc κ) :
    Nonempty (SingleCapWitness X P capArc κ) := by
  classical
  let upper := singleCapUpper capArc κ
  have hvalid :
      ExtendedBoundsValid (X.discountedLower P) upper :=
    singleCap_boundsValid X P capArc κ hcompatible
  have hnotExtended :
      ¬ ∃ n : A → ℤ,
        ExtendedBoundedTransshipment tail head
          (X.discountedLower P) upper
          (lowerSupply tail head I) n := by
    intro hex
    exact hinfeasible
      ((exists_extendedSingleCap_iff X P capArc κ).mp hex)
  have hnotCut :
      ¬ ExtendedHoffmanCutCondition tail head
        (X.discountedLower P) upper
        (lowerSupply tail head I) := by
    intro hcut
    have hex :=
      extendedBoundedTransshipment_of_cut tail head hvalid
        (lowerSupply_sum_zero
          (tail := tail) (head := head) (I := I)) hcut
    exact hnotExtended hex
  unfold ExtendedHoffmanCutCondition at hnotCut
  push Not at hnotCut
  obtain ⟨S, hfinite, hviol⟩ := hnotCut
  have houtSub : outCut tail head S ⊆ {capArc} := by
    intro a ha
    by_contra hne
    have hne' : a ≠ capArc := by
      simpa using hne
    have hu : upper a = none := by
      simp [upper, singleCapUpper, hne']
    exact hfinite a ha hu
  have houtNonempty : (outCut tail head S).Nonempty := by
    by_contra hempty
    have houtEmpty : outCut tail head S = ∅ :=
      Finset.not_nonempty_iff_eq_empty.mp hempty
    obtain ⟨n, hn, hdiv⟩ :=
      lowerSystem_discounted_feasible_m_ge_two X hdec hm P
    have hcross := crossing_identity tail head n S
    have hdivsum :
        (∑ v ∈ S, div tail head n v) =
          ∑ v ∈ S, lowerSupply tail head I v := by
      apply Finset.sum_congr rfl
      intro v _
      exact hdiv v
    rw [hdivsum, houtEmpty] at hcross
    simp only [Finset.sum_empty, zero_sub] at hcross
    have hinLower :
        (∑ a ∈ inCut tail head S, X.discountedLower P a) ≤
          ∑ a ∈ inCut tail head S, n a :=
      Finset.sum_le_sum fun a _ => (hn a).2
    have hupperZero :
        (∑ a ∈ outCut tail head S, (upper a).getD 0) = 0 := by
      rw [houtEmpty]
      simp
    rw [hupperZero] at hviol
    omega
  have houtEq : outCut tail head S = {capArc} := by
    apply Finset.Subset.antisymm houtSub
    obtain ⟨a, ha⟩ := houtNonempty
    have haeq : a = capArc := by
      simpa using houtSub ha
    simpa [haeq] using ha
  have hupperSum :
      (∑ a ∈ outCut tail head S, (upper a).getD 0) = κ := by
    rw [houtEq]
    simp [upper, singleCapUpper]
  rw [hupperSum] at hviol
  refine ⟨{
    set := S
    unique_exit := houtEq
    integer_violation := by omega }⟩

/-- Discounted load has divergence `c b`. -/
theorem K3FractionalFlow.div_discountedLoad
    (X : K3FractionalFlow tail head I)
    (P : DirectedPath tail head I.source (I.terminal 2))
    (v : V) :
    div tail head (X.discountedLoad P) v =
      I.c * (lowerSupply tail head I v : ℝ) := by
  have hcarrier := fractionalT3Carrier_div X v
  have hthird := X.div_normalized 2 v
  have hpath :=
    P.real_div_flow (tail := tail) (head := head) v
  have hid :
      ∀ a,
        X.discountedLoad P a =
          I.c * fractionalT3Carrier X a +
            I.e3 * X.normalized 2 a -
            I.e3 * (P.flow a : ℝ) := by
    intro a
    unfold K3FractionalFlow.discountedLoad
    rw [← fractionalT3Carrier_rounded_identity X a]
  calc
    div tail head (X.discountedLoad P) v =
        I.c * div tail head (fractionalT3Carrier X) v +
          I.e3 * div tail head (X.normalized 2) v -
          I.e3 * div tail head (fun a => (P.flow a : ℝ)) v := by
      unfold div
      simp_rw [hid, Finset.sum_sub_distrib,
        Finset.sum_add_distrib, ← Finset.mul_sum]
      ring
    _ = I.c * (lowerSupply tail head I v : ℝ) := by
      rw [hcarrier, hthird, hpath]
      ring

/-- Cut identity for discounted load at a unique exit. -/
theorem discountedLoad_inCut_sum
    (X : K3FractionalFlow tail head I)
    (P : DirectedPath tail head I.source (I.terminal 2))
    (S : Finset V) (exit : A)
    (hout : outCut tail head S = {exit}) :
    (∑ a ∈ inCut tail head S, X.discountedLoad P a) =
      X.discountedLoad P exit -
        I.c * (∑ v ∈ S, lowerSupply tail head I v : ℤ) := by
  have hcross :=
    crossing_identity tail head (X.discountedLoad P) S
  have hdivsum :
      (∑ v ∈ S, div tail head (X.discountedLoad P) v) =
        I.c * (∑ v ∈ S, lowerSupply tail head I v : ℤ) := by
    calc
      (∑ v ∈ S, div tail head (X.discountedLoad P) v) =
          ∑ v ∈ S,
            I.c * (lowerSupply tail head I v : ℝ) := by
        apply Finset.sum_congr rfl
        intro v _
        exact X.div_discountedLoad P v
      _ = I.c * (∑ v ∈ S, lowerSupply tail head I v : ℤ) := by
        push_cast
        rw [Finset.mul_sum]
  rw [hout] at hcross
  simp only [Finset.sum_singleton] at hcross
  rw [hdivsum] at hcross
  linarith

/-- Normalized second-commodity cut identity at a unique exit. -/
theorem normalizedSecond_inCut_sum
    (X : K3FractionalFlow tail head I)
    (S : Finset V) (exit : A)
    (hout : outCut tail head S = {exit}) :
    (∑ a ∈ inCut tail head S, X.normalized 1 a) =
      X.normalized 1 exit +
        (if I.terminal 1 ∈ S then 1 else 0) -
        if I.source ∈ S then 1 else 0 := by
  have hcross :=
    crossing_identity tail head (X.normalized 1) S
  have hdivsum :
      (∑ v ∈ S, div tail head (X.normalized 1) v) =
        (if I.source ∈ S then 1 else 0) -
          if I.terminal 1 ∈ S then 1 else 0 := by
    calc
      (∑ v ∈ S, div tail head (X.normalized 1) v) =
          ∑ v ∈ S,
            realEndpointBalance I.source (I.terminal 1) 1 v := by
        apply Finset.sum_congr rfl
        intro v _
        exact X.div_normalized 1 v
      _ = _ := sum_realEndpointBalance _ _ _ _
  rw [hout] at hcross
  simp only [Finset.sum_singleton] at hcross
  rw [hdivsum] at hcross
  linarith

/-- Pointwise lower-count inequality, strict on positive lower support. -/
theorem discountedLower_pointwise_augmented
    (X : K3FractionalFlow tail head I)
    (hdec : ∀ i,
      PathDecomposition tail head I.source (I.terminal i)
        (I.demand i) (X.commodity i))
    (P : DirectedPath tail head I.source (I.terminal 2))
    (a : A) :
    I.c * (X.discountedLower P a : ℝ) ≤
      X.discountedLoad P a + X.lowerWindow a +
        (if X.discountedLower P a = 0
          then I.e3 * (P.flow a : ℝ) else 0) ∧
    (X.discountedLower P a ≠ 0 →
      I.c * (X.discountedLower P a : ℝ) <
        X.discountedLoad P a + X.lowerWindow a +
          (if X.discountedLower P a = 0
            then I.e3 * (P.flow a : ℝ) else 0)) := by
  by_cases hzero : X.discountedLower P a = 0
  · constructor
    · rw [hzero]
      norm_num
      unfold K3FractionalFlow.discountedLoad
      have hroundedNonneg :
          0 ≤ X.roundedAggregate a := by
        unfold K3FractionalFlow.roundedAggregate
        exact add_nonneg
          (add_nonneg
            (mul_nonneg I.e1_pos.le (X.normalized_nonneg 0 a))
            (mul_nonneg I.e2_pos.le (X.normalized_nonneg 1 a)))
          (X.nonneg 2 a)
      have hlower :=
        (k3_window_certificate X hdec).lower_bounds a |>.1
      linarith
    · exact fun h => (h hzero).elim
  · have hpos : 1 ≤ X.discountedLower P a := by
      have hnonneg := X.discountedLower_nonneg P a
      omega
    have hstrict :=
      ceilLower_ge_implies_strict I.e2_pos hpos (le_rfl)
    have hstrictC :
        I.c * (X.discountedLower P a : ℝ) <
          X.discountedLoad P a + X.lowerWindow a := by
      simpa [K3Instance.c, mul_comm] using hstrict
    simp [hzero]
    constructor
    · exact le_of_lt hstrictC
    · exact hstrictC

/-- Summed lower-count bound; the second clause records the corrected
strictness condition. -/
theorem discountedLower_inCut_bound
    (X : K3FractionalFlow tail head I)
    (hdec : ∀ i,
      PathDecomposition tail head I.source (I.terminal i)
        (I.demand i) (X.commodity i))
    (P : DirectedPath tail head I.source (I.terminal 2))
    (S : Finset V) :
    I.c * (∑ a ∈ inCut tail head S, X.discountedLower P a : ℤ) ≤
      (∑ a ∈ inCut tail head S, X.discountedLoad P a) +
        (∑ a ∈ inCut tail head S, X.lowerWindow a) +
        I.e3 * (P.arcCount (inCut tail head S) : ℝ) ∧
    ((∃ a ∈ inCut tail head S, X.discountedLower P a ≠ 0) →
      I.c * (∑ a ∈ inCut tail head S, X.discountedLower P a : ℤ) <
        (∑ a ∈ inCut tail head S, X.discountedLoad P a) +
          (∑ a ∈ inCut tail head S, X.lowerWindow a) +
          I.e3 * (P.arcCount (inCut tail head S) : ℝ)) := by
  let E := inCut tail head S
  let extra : A → ℝ := fun a =>
    if X.discountedLower P a = 0
      then I.e3 * (P.flow a : ℝ) else 0
  have hpoint :
      ∀ a ∈ E,
        I.c * (X.discountedLower P a : ℝ) ≤
          X.discountedLoad P a + X.lowerWindow a + extra a := by
    intro a _
    exact (discountedLower_pointwise_augmented X hdec P a).1
  have hsumPoint :
      (∑ a ∈ E, I.c * (X.discountedLower P a : ℝ)) ≤
        ∑ a ∈ E,
          (X.discountedLoad P a + X.lowerWindow a + extra a) :=
    Finset.sum_le_sum hpoint
  have hextra :
      (∑ a ∈ E, extra a) ≤
        I.e3 * (P.arcCount E : ℝ) := by
    unfold DirectedPath.arcCount
    push_cast
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro a _
    dsimp [extra]
    split_ifs
    · exact le_rfl
    · exact mul_nonneg I.d3_pos.le (by exact_mod_cast P.flow_nonneg a)
  have hweak :
      I.c * (∑ a ∈ E, X.discountedLower P a : ℤ) ≤
        (∑ a ∈ E, X.discountedLoad P a) +
          (∑ a ∈ E, X.lowerWindow a) +
          I.e3 * (P.arcCount E : ℝ) := by
    push_cast
    rw [Finset.mul_sum]
    simp_rw [Finset.sum_add_distrib] at hsumPoint
    linarith
  refine ⟨by simpa [E] using hweak, ?_⟩
  rintro ⟨a, ha, hapos⟩
  have hstrictPoint :=
    (discountedLower_pointwise_augmented X hdec P a).2 hapos
  have hsumStrict :
      (∑ b ∈ E, I.c * (X.discountedLower P b : ℝ)) <
        ∑ b ∈ E,
          (X.discountedLoad P b + X.lowerWindow b + extra b) := by
    apply Finset.sum_lt_sum hpoint
    exact ⟨a, ha, hstrictPoint⟩
  push_cast
  rw [Finset.mul_sum]
  simp_rw [Finset.sum_add_distrib] at hsumStrict
  simpa [E] using lt_of_lt_of_le hsumStrict (by linarith : _ ≤ _)

/-- **K03 / M, exact master inequality for a supplied Hoffman witness.** -/
theorem masterSingleCapInequality
    (X : K3FractionalFlow tail head I)
    (hdec : ∀ i,
      PathDecomposition tail head I.source (I.terminal i)
        (I.demand i) (X.commodity i))
    (P : DirectedPath tail head I.source (I.terminal 2))
    (capArc : A) (κ : ℤ)
    (W : SingleCapWitness X P capArc κ) :
    let ε : ℝ := (P.arcCount (inCut tail head W.set) : ℝ)
    let bracket : ℝ :=
      X.normalized 1 capArc +
        (if I.terminal 1 ∈ W.set then 1 else 0) -
        if I.source ∈ W.set then 1 else 0
    ((κ + 1 : ℤ) : ℝ) * I.c -
        ε * I.e3 - I.rho2 * bracket ≤
      X.discountedLoad P capArc ∧
    ((∃ a ∈ inCut tail head W.set,
        X.discountedLower P a ≠ 0) →
      ((κ + 1 : ℤ) : ℝ) * I.c -
          ε * I.e3 - I.rho2 * bracket <
        X.discountedLoad P capArc) := by
  dsimp
  let B : ℤ := ∑ v ∈ W.set, lowerSupply tail head I v
  let L : ℤ :=
    ∑ a ∈ inCut tail head W.set, X.discountedLower P a
  have hinteger : κ + 1 ≤ B + L := W.integer_violation
  have hintegerReal :
      ((κ + 1 : ℤ) : ℝ) ≤ (B : ℝ) + (L : ℝ) := by
    exact_mod_cast hinteger
  have hscaled :
      ((κ + 1 : ℤ) : ℝ) * I.c ≤
        (B : ℝ) * I.c + (L : ℝ) * I.c := by
    have := mul_le_mul_of_nonneg_right hintegerReal I.e2_pos.le
    simpa [K3Instance.c, add_mul] using this
  have hlower :=
    discountedLower_inCut_bound X hdec P W.set
  have hbeta :=
    discountedLoad_inCut_sum X P W.set capArc W.unique_exit
  have hp2 :=
    normalizedSecond_inCut_sum X W.set capArc W.unique_exit
  have hwindow :
      (∑ a ∈ inCut tail head W.set, X.lowerWindow a) ≤
        I.rho2 *
          (∑ a ∈ inCut tail head W.set, X.normalized 1 a) := by
    calc
      (∑ a ∈ inCut tail head W.set, X.lowerWindow a) ≤
          ∑ a ∈ inCut tail head W.set,
            I.rho2 * X.normalized 1 a := by
        apply Finset.sum_le_sum
        intro a _
        exact (k3_window_certificate X hdec).lower_bounds a |>.2.1
      _ = I.rho2 *
          (∑ a ∈ inCut tail head W.set, X.normalized 1 a) := by
        rw [Finset.mul_sum]
  have hweak : _ := hlower.1
  have hweakCast :
      (L : ℝ) * I.c ≤
        (∑ a ∈ inCut tail head W.set, X.discountedLoad P a) +
          (∑ a ∈ inCut tail head W.set, X.lowerWindow a) +
          I.e3 * (P.arcCount (inCut tail head W.set) : ℝ) := by
    simpa [L, mul_comm] using hweak
  constructor
  · rw [hbeta, hp2] at *
    nlinarith
  · intro hsupport
    have hstrict := hlower.2 hsupport
    have hstrictCast :
        (L : ℝ) * I.c <
          (∑ a ∈ inCut tail head W.set, X.discountedLoad P a) +
            (∑ a ∈ inCut tail head W.set, X.lowerWindow a) +
            I.e3 * (P.arcCount (inCut tail head W.set) : ℝ) := by
      simpa [L, mul_comm] using hstrict
    rw [hbeta, hp2] at *
    nlinarith

/-- **K03, complete form.**  Infeasibility first yields a witness and then
the master inequality. -/
theorem masterSingleCap_of_infeasible
    (X : K3FractionalFlow tail head I)
    (hdec : ∀ i,
      PathDecomposition tail head I.source (I.terminal i)
        (I.demand i) (X.commodity i))
    (hm : (2 : ℤ) ≤ I.m)
    (P : DirectedPath tail head I.source (I.terminal 2))
    (capArc : A) (κ : ℤ)
    (hcompatible : X.discountedLower P capArc ≤ κ)
    (hinfeasible : ¬ SingleCapFeasible X P capArc κ) :
    ∃ W : SingleCapWitness X P capArc κ,
      let ε : ℝ := (P.arcCount (inCut tail head W.set) : ℝ)
      let bracket : ℝ :=
        X.normalized 1 capArc +
          (if I.terminal 1 ∈ W.set then 1 else 0) -
          if I.source ∈ W.set then 1 else 0
      ((κ + 1 : ℤ) : ℝ) * I.c -
          ε * I.e3 - I.rho2 * bracket ≤
        X.discountedLoad P capArc ∧
      ((∃ a ∈ inCut tail head W.set,
          X.discountedLower P a ≠ 0) →
        ((κ + 1 : ℤ) : ℝ) * I.c -
            ε * I.e3 - I.rho2 * bracket <
          X.discountedLoad P capArc) := by
  let W :=
    Classical.choice
      (exists_singleCapWitness_of_infeasible
        X hdec hm P capArc κ hcompatible hinfeasible)
  exact ⟨W, masterSingleCapInequality X hdec P capArc κ W⟩

/-- **K04 / TC.**  In the `m ≥ 2` regime a thin arc admits the cap
`1 + 1_P(a)`. -/
theorem thinCap_feasible_m_ge_two
    (X : K3FractionalFlow tail head I)
    (hdec : ∀ i,
      PathDecomposition tail head I.source (I.terminal i)
        (I.demand i) (X.commodity i))
    (hm : (2 : ℤ) ≤ I.m)
    (P : DirectedPath tail head I.source (I.terminal 2))
    (capArc : A)
    (hthin : X.Thin capArc) :
    SingleCapFeasible X P capArc (1 + P.flow capArc) := by
  have hlowerZero : X.discountedLower P capArc = 0 := by
    have hle :=
      X.discountedLower_le_undiscountedLower P capArc
    have hzero :=
      (k3_window_certificate X hdec).thin_lower_zero capArc hthin
    have hnonneg := X.discountedLower_nonneg P capArc
    omega
  have hcompatible :
      X.discountedLower P capArc ≤ 1 + P.flow capArc := by
    rw [hlowerZero]
    have hp := P.flow_nonneg capArc
    omega
  by_contra hinfeasible
  obtain ⟨W, hmaster⟩ :=
    masterSingleCap_of_infeasible X hdec hm P capArc
      (1 + P.flow capArc) hcompatible hinfeasible
  have hbetaThin : X.discountedLoad P capArc < I.e3 := by
    have hwindow := k3_window_certificate X hdec
    have hdiff := hwindow.load_difference_bounds capArc |>.1
    have hPnonneg : 0 ≤ I.e3 * (P.flow capArc : ℝ) := by
      exact mul_nonneg I.d3_pos.le
        (by exact_mod_cast P.flow_nonneg capArc)
    unfold K3FractionalFlow.discountedLoad
    unfold K3FractionalFlow.Thin at hthin
    change X.aggregate capArc < I.e3 at hthin
    linarith
  have h2e3 := two_e3_le_c_of_two_le_m (I := I) hm
  have hrho := I.rho2_lt_e3
  have hrhoNonneg := I.rho2_nonneg
  have he3c : I.e3 ≤ I.c := by
    simpa [K3Instance.c] using I.e3_le_e2
  have hp2nonneg := X.normalized_nonneg 1 capArc
  have hp2one := X.normalized_le_one hdec 1 capArc
  have hjnonneg : 0 ≤ (P.flow capArc : ℝ) := by
    exact_mod_cast P.flow_nonneg capArc
  have hjone : (P.flow capArc : ℝ) ≤ 1 := by
    exact_mod_cast P.flow_le_one capArc
  have hcapCast :
      (((1 + P.flow capArc + 1 : ℤ) : ℝ)) =
        2 + (P.flow capArc : ℝ) := by
    push_cast
    ring
  by_cases hs : I.source ∈ W.set
  · have heps :
        (P.arcCount (inCut tail head W.set) : ℝ) ≤
          (P.flow capArc : ℝ) := by
      exact_mod_cast
        (P.inCount_le_uniqueExit_of_source_mem
          W.set capArc W.unique_exit hs)
    have hbracket :
        X.normalized 1 capArc +
            (if I.terminal 1 ∈ W.set then 1 else 0) - 1 ≤ 1 := by
      split_ifs <;> linarith
    have hepsMul :
        (P.arcCount (inCut tail head W.set) : ℝ) * I.e3 ≤
          (P.flow capArc : ℝ) * I.e3 :=
      mul_le_mul_of_nonneg_right heps I.d3_pos.le
    have hbracketMul :
        I.rho2 *
            (X.normalized 1 capArc +
              (if I.terminal 1 ∈ W.set then 1 else 0) - 1) ≤
          I.rho2 * 1 :=
      mul_le_mul_of_nonneg_left hbracket hrhoNonneg
    have hjComp :
        (P.flow capArc : ℝ) * I.e3 ≤
          (P.flow capArc : ℝ) * I.c :=
      mul_le_mul_of_nonneg_left he3c hjnonneg
    dsimp at hmaster
    rw [if_pos hs] at hmaster
    rw [hcapCast] at hmaster
    nlinarith [hmaster.1, hepsMul, hbracketMul, hjComp]
  · have heps :
        (P.arcCount (inCut tail head W.set) : ℝ) ≤
          (P.flow capArc : ℝ) +
            (if I.terminal 2 ∈ W.set then 1 else 0) := by
      exact_mod_cast
        (P.inCount_le_uniqueExit_of_source_not_mem
          W.set capArc W.unique_exit hs)
    have hbracket :
        X.normalized 1 capArc +
            (if I.terminal 1 ∈ W.set then 1 else 0) ≤ 2 := by
      split_ifs <;> linarith
    have ht3bound :
        (if I.terminal 2 ∈ W.set then (1 : ℝ) else 0) ≤ 1 := by
      split_ifs <;> norm_num
    have hepsMul :
        (P.arcCount (inCut tail head W.set) : ℝ) * I.e3 ≤
          ((P.flow capArc : ℝ) +
            (if I.terminal 2 ∈ W.set then 1 else 0)) * I.e3 :=
      mul_le_mul_of_nonneg_right heps I.d3_pos.le
    have hbracketMul :
        I.rho2 *
            (X.normalized 1 capArc +
              (if I.terminal 1 ∈ W.set then 1 else 0)) ≤
          I.rho2 * 2 :=
      mul_le_mul_of_nonneg_left hbracket hrhoNonneg
    have ht3Mul :
        (if I.terminal 2 ∈ W.set then (1 : ℝ) else 0) * I.e3 ≤
          1 * I.e3 :=
      mul_le_mul_of_nonneg_right ht3bound I.d3_pos.le
    have hjComp :
        (P.flow capArc : ℝ) * I.e3 ≤
          (P.flow capArc : ℝ) * I.c :=
      mul_le_mul_of_nonneg_left he3c hjnonneg
    dsimp at hmaster
    rw [if_neg hs] at hmaster
    rw [hcapCast] at hmaster
    nlinarith [hmaster.1, hepsMul, hbracketMul, ht3Mul, hjComp]

/-- **K06 / SC, corrected `m ≥ 2` form.**  If the discounted upper count
at the capped arc is at most `q`, a Hoffman witness for the `q`-cap cannot
contain the source.  This theorem says nothing about `m = 1`; the historical
`m = 1` add-on incorrectly invoked the `m ≥ 2` master theorem. -/
theorem splitCap_witness_source_not_mem_m_ge_two
    (X : K3FractionalFlow tail head I)
    (hdec : ∀ i,
      PathDecomposition tail head I.source (I.terminal i)
        (I.demand i) (X.commodity i))
    (hm : (2 : ℤ) ≤ I.m)
    (P : DirectedPath tail head I.source (I.terminal 2))
    (capArc : A)
    (hupper : X.discountedUpper P capArc ≤ I.q)
    (W : SingleCapWitness X P capArc I.q) :
    I.source ∉ W.set := by
  intro hs
  have hmaster :=
    masterSingleCapInequality X hdec P capArc I.q W
  dsimp at hmaster
  rw [if_pos hs] at hmaster
  have hoverflow :=
    X.discountedLoad_lt_discountedUpper P capArc
  have hupperReal :
      (X.discountedUpper P capArc : ℝ) ≤ (I.q : ℝ) := by
    exact_mod_cast hupper
  have hupperMul :
      I.c * (X.discountedUpper P capArc : ℝ) ≤
        I.c * (I.q : ℝ) :=
    mul_le_mul_of_nonneg_left hupperReal I.e2_pos.le
  have hbetaUpper :
      X.discountedLoad P capArc <
        I.c * (I.q : ℝ) + X.upperWindow capArc := by
    linarith
  have heps :
      (P.arcCount (inCut tail head W.set) : ℝ) ≤
        (P.flow capArc : ℝ) := by
    exact_mod_cast
      (P.inCount_le_uniqueExit_of_source_mem
        W.set capArc W.unique_exit hs)
  have hepsMul :
      (P.arcCount (inCut tail head W.set) : ℝ) * I.e3 ≤
        (P.flow capArc : ℝ) * I.e3 :=
    mul_le_mul_of_nonneg_right heps I.d3_pos.le
  have hp2nonneg := X.normalized_nonneg 1 capArc
  have hp2one := X.normalized_le_one hdec 1 capArc
  have hbracket :
      X.normalized 1 capArc +
          (if I.terminal 1 ∈ W.set then 1 else 0) - 1 ≤
        X.normalized 1 capArc := by
    split_ifs <;> linarith
  have hbracketMul :
      I.rho2 *
          (X.normalized 1 capArc +
            (if I.terminal 1 ∈ W.set then 1 else 0) - 1) ≤
        I.rho2 * X.normalized 1 capArc :=
    mul_le_mul_of_nonneg_left hbracket I.rho2_nonneg
  have hwindow :
      X.upperWindow capArc ≤
        I.rho2 * (1 - X.normalized 1 capArc) :=
    (k3_window_certificate X hdec).upper_bounds capArc |>.2.1
  have hjnonneg : 0 ≤ (P.flow capArc : ℝ) := by
    exact_mod_cast P.flow_nonneg capArc
  have hjone : (P.flow capArc : ℝ) ≤ 1 := by
    exact_mod_cast P.flow_le_one capArc
  have hjMul :
      (P.flow capArc : ℝ) * I.e3 ≤ I.e3 :=
    (mul_le_mul_of_nonneg_right hjone I.d3_pos.le).trans_eq
      (one_mul I.e3)
  have h2e3 := two_e3_le_c_of_two_le_m (I := I) hm
  have hrho := I.rho2_lt_e3
  have hqCast : (((I.q + 1 : ℤ) : ℝ)) = (I.q : ℝ) + 1 := by
    push_cast
    rfl
  rw [hqCast] at hmaster
  nlinarith [hmaster.1, hepsMul, hbracketMul, hwindow, hjMul]

/-- **K06a.**  A `q`-capped arc shared by `R` has residual height strictly
below the full first-demand value. -/
theorem splitCap_residualHeight_lt_e1
    (n : A → ℤ)
    (R : DirectedPath tail head I.source (I.terminal 1))
    (a : A)
    (hcap : n a ≤ I.q)
    (hR : R.flow a = 1) :
    I.c * ((n a - R.flow a : ℤ) : ℝ) < I.e1 := by
  have hc : 0 < I.c := by
    simpa [K3Instance.c] using I.e2_pos
  have he1 : I.e1 = (I.q : ℝ) * I.c := rfl
  have hn : n a - R.flow a ≤ I.q - 1 := by omega
  have hnreal :
      ((n a - R.flow a : ℤ) : ℝ) ≤ (I.q : ℝ) - 1 := by
    exact_mod_cast hn
  have hscaled :=
    mul_le_mul_of_nonneg_left hnreal hc.le
  rw [he1]
  nlinarith [hscaled]

end Msverify

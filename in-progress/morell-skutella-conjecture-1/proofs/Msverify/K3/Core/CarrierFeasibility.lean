/-
# CarrierFeasibility.lean — Stage 3 carrier feasibility

This file starts the graph-level formalization of the audited K3 carrier
layer.  The path-decomposition theorem remains an explicit premise (`hdec`);
Gale--Hoffman is the proved finite theorem in
`Shared/IntegralTransshipment.lean`.

The first completed result is K01/L1, including both the undiscounted and
discounted lower systems in the regime `m ≥ 2`.
-/
import Msverify.Foundations
import Msverify.Shared.DAGPathExtraction

namespace Msverify

open K3Instance K3FractionalFlow

variable {V A : Type*} [Fintype V] [Fintype A]
variable [DecidableEq V] [DecidableEq A]
variable {tail head : A → V}
variable {I : K3Instance tail head}

omit [Fintype V] in
/-- Normalizing a commodity flow by its positive demand gives a unit
source--terminal flow. -/
theorem K3FractionalFlow.div_normalized
    (X : K3FractionalFlow tail head I) (i : Commodity3) (v : V) :
    div tail head (X.normalized i) v =
      realEndpointBalance I.source (I.terminal i) 1 v := by
  change
    div tail head (fun a => X.commodity i a / I.demand i) v =
      realEndpointBalance I.source (I.terminal i) 1 v
  have hfun :
      (fun a => X.commodity i a / I.demand i) =
        fun a => (1 / I.demand i) * X.commodity i a := by
    funext a
    field_simp [ne_of_gt (I.demand_pos i)]
  rw [hfun]
  rw [div_const_mul, X.divergence]
  rw [realEndpointBalance_mul]
  field_simp [ne_of_gt (I.demand_pos i)]

/-- Exact normalized inflow of a successor-closed set not containing the
common source. -/
theorem K3FractionalFlow.normalized_inCut_sum
    (X : K3FractionalFlow tail head I)
    (i : Commodity3) (S : Finset V)
    (hclosed : SuccessorClosed tail head S)
    (hs : I.source ∉ S) :
    (∑ a ∈ inCut tail head S, X.normalized i a) =
      if I.terminal i ∈ S then 1 else 0 := by
  have hcross := crossing_identity tail head (X.normalized i) S
  have hbalance := sum_realEndpointBalance
    I.source (I.terminal i) 1 S
  have hout : outCut tail head S = ∅ := hclosed
  have hdiv :
      (∑ v ∈ S, div tail head (X.normalized i) v) =
        -(∑ a ∈ inCut tail head S, X.normalized i a) := by
    rw [hout] at hcross
    simpa using hcross
  calc
    (∑ a ∈ inCut tail head S, X.normalized i a) =
        -(∑ v ∈ S, div tail head (X.normalized i) v) := by
      linarith
    _ = -(∑ v ∈ S,
        realEndpointBalance I.source (I.terminal i) 1 v) := by
      apply congrArg Neg.neg
      apply Finset.sum_congr rfl
      intro v _
      exact X.div_normalized i v
    _ = (if I.terminal i ∈ S then 1 else 0) := by
      rw [hbalance]
      simp [hs]

/-- Exact commodity inflow of a successor-closed set not containing the
common source. -/
theorem K3FractionalFlow.commodity_inCut_sum
    (X : K3FractionalFlow tail head I)
    (i : Commodity3) (S : Finset V)
    (hclosed : SuccessorClosed tail head S)
    (hs : I.source ∉ S) :
    (∑ a ∈ inCut tail head S, X.commodity i a) =
      if I.terminal i ∈ S then I.demand i else 0 := by
  have hcross := crossing_identity tail head (X.commodity i) S
  have hbalance := sum_realEndpointBalance
    I.source (I.terminal i) (I.demand i) S
  have hout : outCut tail head S = ∅ := hclosed
  have hdiv :
      (∑ v ∈ S, div tail head (X.commodity i) v) =
        -(∑ a ∈ inCut tail head S, X.commodity i a) := by
    rw [hout] at hcross
    simpa using hcross
  calc
    (∑ a ∈ inCut tail head S, X.commodity i a) =
        -(∑ v ∈ S, div tail head (X.commodity i) v) := by
      linarith
    _ = -(∑ v ∈ S,
        realEndpointBalance I.source (I.terminal i) (I.demand i) v) := by
      apply congrArg Neg.neg
      apply Finset.sum_congr rfl
      intro v _
      exact X.divergence i v
    _ = (if I.terminal i ∈ S then I.demand i else 0) := by
      rw [hbalance]
      simp [hs]

/-- Exact sum of the lower-system supply on a set not containing the
source. -/
theorem lowerSupply_sum_of_source_not_mem
    (S : Finset V) (hs : I.source ∉ S) :
    (∑ v ∈ S, lowerSupply tail head I v) =
      -((if I.terminal 0 ∈ S then I.q else 0) +
        (if I.terminal 1 ∈ S then 1 else 0)) := by
  classical
  unfold lowerSupply
  simp_rw [Finset.sum_sub_distrib]
  rw [Finset.sum_ite_eq', Finset.sum_ite_eq',
    Finset.sum_ite_eq']
  simp [hs]
  ring

/-- The lower-system supply sums to zero on the whole finite graph. -/
theorem lowerSupply_sum_zero :
    ∑ v, lowerSupply tail head I v = 0 := by
  classical
  have h :=
    (k3_supply_sums_zero (tail := tail) (head := head) (I := I)
      (Finset.univ : Finset V) (by simp) (fun _ => by simp)).1
  simpa using h

/-- Exact sum of the absorbed supply on a set not containing the source. -/
theorem absorbedSupply_sum_of_source_not_mem
    (S : Finset V) (hs : I.source ∉ S) :
    (∑ v ∈ S, absorbedSupply tail head I v) =
      -((if I.terminal 0 ∈ S then I.q else 0) +
        (if I.terminal 1 ∈ S then 1 else 0) +
        (if I.terminal 2 ∈ S then 1 else 0)) := by
  classical
  unfold absorbedSupply
  simp_rw [Finset.sum_sub_distrib]
  rw [Finset.sum_ite_eq', Finset.sum_ite_eq',
    Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp [hs]
  ring

/-- The absorbed supply sums to zero on the whole finite graph. -/
theorem absorbedSupply_sum_zero :
    ∑ v, absorbedSupply tail head I v = 0 := by
  classical
  have h :=
    (k3_supply_sums_zero (tail := tail) (head := head) (I := I)
      (Finset.univ : Finset V) (by simp) (fun _ => by simp)).2
  simpa using h

/-- Positive total weight in the explicit F02 decomposition supplies an
actual stored directed path. -/
theorem PathDecomposition.path_nonempty
    {s t : V} {value : ℝ} {flow : A → ℝ}
    (hdec : PathDecomposition tail head s t value flow)
    (hvalue : 0 < value) :
    Nonempty (DirectedPath tail head s t) := by
  classical
  obtain ⟨weight, hweight, hsum, _⟩ := hdec
  have hpositive : ∃ p, 0 < weight p := by
    by_contra h
    push Not at h
    have hzero : ∀ p, weight p = 0 := by
      intro p
      exact le_antisymm (h p) (hweight p)
    have hsumzero : ∑ p, weight p = 0 := by
      apply Finset.sum_eq_zero
      intro p _
      exact hzero p
    linarith
  obtain ⟨p, _⟩ := hpositive
  exact ⟨p⟩

/-- The rounded aggregate entering a successor-closed set is the exact
rounded terminal demand. -/
theorem K3FractionalFlow.roundedAggregate_inCut_sum
    (X : K3FractionalFlow tail head I)
    (S : Finset V)
    (hclosed : SuccessorClosed tail head S)
    (hs : I.source ∉ S) :
    (∑ a ∈ inCut tail head S, X.roundedAggregate a) =
      I.e1 * (if I.terminal 0 ∈ S then 1 else 0) +
      I.e2 * (if I.terminal 1 ∈ S then 1 else 0) +
      (if I.terminal 2 ∈ S then I.e3 else 0) := by
  classical
  simp_rw [K3FractionalFlow.roundedAggregate]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  simp_rw [← Finset.mul_sum]
  rw [X.normalized_inCut_sum 0 S hclosed hs,
    X.normalized_inCut_sum 1 S hclosed hs,
    X.commodity_inCut_sum 2 S hclosed hs]
  simp [K3Instance.e3, K3Instance.d3]

/-- The lower-window mass entering a successor-closed set is bounded by the
middle residual exactly as in the paper proof of L1. -/
theorem K3FractionalFlow.lowerWindow_inCut_sum_le
    (X : K3FractionalFlow tail head I)
    (hdec : ∀ i,
      PathDecomposition tail head I.source (I.terminal i)
        (I.demand i) (X.commodity i))
    (S : Finset V)
    (hclosed : SuccessorClosed tail head S)
    (hs : I.source ∉ S) :
    (∑ a ∈ inCut tail head S, X.lowerWindow a) ≤
      I.rho2 * (if I.terminal 1 ∈ S then 1 else 0) := by
  have hwindow := k3_window_certificate X hdec
  calc
    (∑ a ∈ inCut tail head S, X.lowerWindow a) ≤
        ∑ a ∈ inCut tail head S,
          I.rho2 * X.normalized 1 a := by
      exact Finset.sum_le_sum fun a _ => (hwindow.lower_bounds a).2.1
    _ = I.rho2 *
        (∑ a ∈ inCut tail head S, X.normalized 1 a) := by
      simp_rw [← Finset.mul_sum]
    _ = I.rho2 * (if I.terminal 1 ∈ S then 1 else 0) := by
      rw [X.normalized_inCut_sum 1 S hclosed hs]

/-- The undiscounted lower count is nonnegative. -/
theorem K3FractionalFlow.undiscountedLower_nonneg
    (X : K3FractionalFlow tail head I) (a : A) :
    0 ≤ X.undiscountedLower a := by
  unfold K3FractionalFlow.undiscountedLower
  exact Int.ceil_nonneg
    (div_nonneg (le_max_left 0 _) I.e2_pos.le)

/-- The strict pointwise support estimate needed to sum the integer lower
counts. -/
theorem K3FractionalFlow.undiscountedLower_lt
    (X : K3FractionalFlow tail head I)
    (hdec : ∀ i,
      PathDecomposition tail head I.source (I.terminal i)
        (I.demand i) (X.commodity i))
    (a : A) (ha : X.undiscountedLower a ≠ 0) :
    (X.undiscountedLower a : ℝ) <
      (X.roundedAggregate a + X.lowerWindow a) / I.c :=
  (k3_window_certificate X hdec).lower_support a ha |>.1

/-- A zero lower count is weakly bounded by the same nonnegative real
quantity. -/
theorem K3FractionalFlow.undiscountedLower_zero_le
    (X : K3FractionalFlow tail head I)
    (hdec : ∀ i,
      PathDecomposition tail head I.source (I.terminal i)
        (I.demand i) (X.commodity i))
    (a : A) (ha : X.undiscountedLower a = 0) :
    (X.undiscountedLower a : ℝ) ≤
      (X.roundedAggregate a + X.lowerWindow a) / I.c := by
  rw [ha]
  have hwindow := k3_window_certificate X hdec
  have hrounded :
      0 ≤ X.roundedAggregate a := by
    rw [X.roundedAggregate_eq_rounded]
    unfold FoundationWindow.rounded
    have hq : (0 : ℝ) ≤ (I.q : ℝ) := by
      have hq1 := I.one_le_q
      have : (0 : ℤ) ≤ I.q := by omega
      exact_mod_cast this
    have hc : 0 ≤ I.c := I.e2_pos.le
    nlinarith [
      mul_nonneg (mul_nonneg hq hc)
        (X.normalized_nonneg 0 a),
      mul_nonneg hc (X.normalized_nonneg 1 a),
      X.nonneg 2 a]
  simpa [K3Instance.c] using
    (div_nonneg
      (add_nonneg hrounded (hwindow.lower_bounds a).1)
      I.e2_pos.le)

/-- Sum of the integer lower counts over a nonempty-support finite arc set
is strictly below the corresponding rounded/window mass divided by `c`. -/
theorem K3FractionalFlow.sum_undiscountedLower_lt
    (X : K3FractionalFlow tail head I)
    (hdec : ∀ i,
      PathDecomposition tail head I.source (I.terminal i)
        (I.demand i) (X.commodity i))
    (E : Finset A)
    (hsupport : ∃ a ∈ E, X.undiscountedLower a ≠ 0) :
    ((∑ a ∈ E, X.undiscountedLower a : ℤ) : ℝ) <
      (∑ a ∈ E, (X.roundedAggregate a + X.lowerWindow a)) / I.c := by
  push_cast
  rw [Finset.sum_div]
  apply Finset.sum_lt_sum
  · intro a ha
    by_cases hzero : X.undiscountedLower a = 0
    · exact X.undiscountedLower_zero_le hdec a hzero
    · exact le_of_lt (X.undiscountedLower_lt hdec a hzero)
  · obtain ⟨a, haE, ha⟩ := hsupport
    exact ⟨a, haE, X.undiscountedLower_lt hdec a ha⟩

/-- The exact successor-closed cut inequality for the undiscounted lower
system in the regime `m ≥ 2`. -/
theorem undiscountedLower_successorClosed_cut
    (X : K3FractionalFlow tail head I)
    (hdec : ∀ i,
      PathDecomposition tail head I.source (I.terminal i)
        (I.demand i) (X.commodity i))
    (hm : (2 : ℤ) ≤ I.m)
    (S : Finset V)
    (hclosed : SuccessorClosed tail head S) :
    (∑ v ∈ S, lowerSupply tail head I v) ≤
      -(∑ a ∈ inCut tail head S, X.undiscountedLower a) := by
  classical
  by_cases hs : I.source ∈ S
  · let p3 : DirectedPath tail head I.source (I.terminal 2) :=
      Classical.choice
        (PathDecomposition.path_nonempty (hdec 2) (I.demand_pos 2))
    have hcert := X.successor_closed_certificate hdec p3 S hclosed hs
    rw [hcert.lower_supply_sum_zero]
    have hzero :
        ∑ a ∈ inCut tail head S, X.undiscountedLower a = 0 := by
      apply Finset.sum_eq_zero
      intro a ha
      exact (hcert.in_cut_zero a ha).undiscounted_lower_zero
    rw [hzero]
    simp
  · have hs' : I.source ∉ S := hs
    let R : ℤ :=
      (if I.terminal 0 ∈ S then I.q else 0) +
        (if I.terminal 1 ∈ S then 1 else 0)
    have hb :
        (∑ v ∈ S, lowerSupply tail head I v) = -R := by
      simpa [R] using
        lowerSupply_sum_of_source_not_mem
          (tail := tail) (head := head) (I := I) S hs'
    rw [hb, neg_le_neg_iff]
    have hRnonneg : 0 ≤ R := by
      dsimp [R]
      have hq1 := I.one_le_q
      have hq : 0 ≤ I.q := by omega
      split_ifs <;> omega
    by_cases hsupport :
        ∃ a ∈ inCut tail head S, X.undiscountedLower a ≠ 0
    · have hsum :=
        X.sum_undiscountedLower_lt hdec (inCut tail head S) hsupport
      have hrounded :=
        X.roundedAggregate_inCut_sum S hclosed hs'
      have hlower :=
        X.lowerWindow_inCut_sum_le hdec S hclosed hs'
      have hmreal : (2 : ℝ) ≤ (I.m : ℝ) := by exact_mod_cast hm
      have hcEq : I.c = (I.m : ℝ) * I.e3 := by
        rfl
      have h2e3 : 2 * I.e3 ≤ I.c := by
        rw [hcEq]
        exact mul_le_mul_of_nonneg_right hmreal I.d3_pos.le
      have hextra :
          (if I.terminal 2 ∈ S then I.e3 else 0) +
              I.rho2 * (if I.terminal 1 ∈ S then 1 else 0) <
            I.c := by
        have hrho := I.rho2_lt_e3
        have he3 : 0 < I.e3 := by
          simpa [K3Instance.e3] using I.d3_pos
        split_ifs <;> nlinarith
      have hmass :
          (∑ a ∈ inCut tail head S,
              (X.roundedAggregate a + X.lowerWindow a)) <
            ((R + 1 : ℤ) : ℝ) * I.c := by
        have he1 : I.e1 = (I.q : ℝ) * I.c := rfl
        have he2 : I.e2 = I.c := rfl
        have hsumle :
            (∑ a ∈ inCut tail head S,
                (X.roundedAggregate a + X.lowerWindow a)) ≤
              (I.e1 * (if I.terminal 0 ∈ S then 1 else 0) +
                I.e2 * (if I.terminal 1 ∈ S then 1 else 0) +
                (if I.terminal 2 ∈ S then I.e3 else 0)) +
                I.rho2 *
                  (if I.terminal 1 ∈ S then 1 else 0) := by
          rw [Finset.sum_add_distrib, hrounded]
          linarith
        calc
          (∑ a ∈ inCut tail head S,
              (X.roundedAggregate a + X.lowerWindow a)) ≤
              (I.e1 * (if I.terminal 0 ∈ S then 1 else 0) +
                I.e2 * (if I.terminal 1 ∈ S then 1 else 0) +
                (if I.terminal 2 ∈ S then I.e3 else 0)) +
                I.rho2 *
                  (if I.terminal 1 ∈ S then 1 else 0) := hsumle
          _ = (R : ℝ) * I.c +
              ((if I.terminal 2 ∈ S then I.e3 else 0) +
                I.rho2 *
                  (if I.terminal 1 ∈ S then 1 else 0)) := by
            dsimp [R]
            rw [he1, he2]
            push_cast
            split_ifs <;> ring
          _ < (R : ℝ) * I.c + I.c := by
            nlinarith [hextra]
          _ = ((R + 1 : ℤ) : ℝ) * I.c := by
            push_cast
            ring
      have hc : 0 < I.c := I.e2_pos
      have hsum' :
          ((∑ a ∈ inCut tail head S,
              X.undiscountedLower a : ℤ) : ℝ) <
            ((R + 1 : ℤ) : ℝ) := by
        calc
          ((∑ a ∈ inCut tail head S,
              X.undiscountedLower a : ℤ) : ℝ) <
              (∑ a ∈ inCut tail head S,
                (X.roundedAggregate a + X.lowerWindow a)) / I.c :=
            hsum
          _ < (((R + 1 : ℤ) : ℝ) * I.c) / I.c :=
            (div_lt_div_iff_of_pos_right hc).2 hmass
          _ = ((R + 1 : ℤ) : ℝ) := by field_simp
      have hint :
          (∑ a ∈ inCut tail head S, X.undiscountedLower a) < R + 1 := by
        exact_mod_cast hsum'
      omega
    · push Not at hsupport
      have hzero :
          ∑ a ∈ inCut tail head S, X.undiscountedLower a = 0 := by
        apply Finset.sum_eq_zero
        intro a ha
        exact hsupport a ha
      rw [hzero]
      exact hRnonneg

/-- **K01 / L1 (undiscounted form).**  In the open regime with `m ≥ 2`,
the undiscounted lower system has a nonnegative integral carrier.  F02 is
the explicit decomposition premise. -/
theorem lowerSystem_undiscounted_feasible_m_ge_two
    (X : K3FractionalFlow tail head I)
    (hdec : ∀ i,
      PathDecomposition tail head I.source (I.terminal i)
        (I.demand i) (X.commodity i))
    (hm : (2 : ℤ) ≤ I.m) :
    ∃ n : A → ℤ,
      (∀ a, 0 ≤ n a ∧ X.undiscountedLower a ≤ n a) ∧
      ∀ v, div tail head n v = lowerSupply tail head I v := by
  classical
  let upper : A → ExtendedUpper := fun _ => none
  have hvalid :
      ExtendedBoundsValid X.undiscountedLower upper := by
    intro a
    refine ⟨X.undiscountedLower_nonneg a, ?_⟩
    intro u hu
    simp [upper] at hu
  have hcut :
      ExtendedHoffmanCutCondition tail head
        X.undiscountedLower upper (lowerSupply tail head I) := by
    intro S
    by_cases hout : (outCut tail head S).Nonempty
    · left
      obtain ⟨a, ha⟩ := hout
      exact ⟨a, ha, rfl⟩
    · right
      have hclosed : SuccessorClosed tail head S := by
        exact Finset.not_nonempty_iff_eq_empty.mp hout
      simp [upper, hclosed]
      exact undiscountedLower_successorClosed_cut X hdec hm S hclosed
  obtain ⟨n, hn⟩ :=
    extendedBoundedTransshipment_of_cut tail head
      hvalid (lowerSupply_sum_zero (tail := tail) (head := head) (I := I))
      hcut
  refine ⟨n, ?_, hn.2⟩
  intro a
  exact ⟨(X.undiscountedLower_nonneg a).trans (hn.1 a).1,
    (hn.1 a).1⟩

/-- **K01 / L1 (discounted form).**  Every fixed third path admits a
nonnegative integral carrier above the discounted lower windows. -/
theorem lowerSystem_discounted_feasible_m_ge_two
    (X : K3FractionalFlow tail head I)
    (hdec : ∀ i,
      PathDecomposition tail head I.source (I.terminal i)
        (I.demand i) (X.commodity i))
    (hm : (2 : ℤ) ≤ I.m)
    (p3 : DirectedPath tail head I.source (I.terminal 2)) :
    ∃ n : A → ℤ,
      (∀ a, 0 ≤ n a ∧ X.discountedLower p3 a ≤ n a) ∧
      ∀ v, div tail head n v = lowerSupply tail head I v := by
  obtain ⟨n, hn, hdiv⟩ :=
    lowerSystem_undiscounted_feasible_m_ge_two X hdec hm
  refine ⟨n, ?_, hdiv⟩
  intro a
  exact ⟨(hn a).1,
    (X.discountedLower_le_undiscountedLower p3 a).trans (hn a).2⟩

/-- The exact successor-closed cut inequality for the absorbed lower
system when `m=1`. -/
theorem absorbedLower_successorClosed_cut
    (X : K3FractionalFlow tail head I)
    (hdec : ∀ i,
      PathDecomposition tail head I.source (I.terminal i)
        (I.demand i) (X.commodity i))
    (hm : I.m = 1)
    (S : Finset V)
    (hclosed : SuccessorClosed tail head S) :
    (∑ v ∈ S, absorbedSupply tail head I v) ≤
      -(∑ a ∈ inCut tail head S, X.undiscountedLower a) := by
  classical
  by_cases hs : I.source ∈ S
  · let p3 : DirectedPath tail head I.source (I.terminal 2) :=
      Classical.choice
        (PathDecomposition.path_nonempty (hdec 2) (I.demand_pos 2))
    have hcert := X.successor_closed_certificate hdec p3 S hclosed hs
    rw [hcert.absorbed_supply_sum_zero]
    have hzero :
        ∑ a ∈ inCut tail head S, X.undiscountedLower a = 0 := by
      apply Finset.sum_eq_zero
      intro a ha
      exact (hcert.in_cut_zero a ha).undiscounted_lower_zero
    rw [hzero]
    simp
  · have hs' : I.source ∉ S := hs
    let R : ℤ :=
      (if I.terminal 0 ∈ S then I.q else 0) +
        (if I.terminal 1 ∈ S then 1 else 0) +
        (if I.terminal 2 ∈ S then 1 else 0)
    have hb :
        (∑ v ∈ S, absorbedSupply tail head I v) = -R := by
      simpa [R] using
        absorbedSupply_sum_of_source_not_mem
          (tail := tail) (head := head) (I := I) S hs'
    rw [hb, neg_le_neg_iff]
    have hRnonneg : 0 ≤ R := by
      dsimp [R]
      have hq1 := I.one_le_q
      have hq : 0 ≤ I.q := by omega
      split_ifs <;> omega
    by_cases hsupport :
        ∃ a ∈ inCut tail head S, X.undiscountedLower a ≠ 0
    · have hsum :=
        X.sum_undiscountedLower_lt hdec (inCut tail head S) hsupport
      have hrounded :=
        X.roundedAggregate_inCut_sum S hclosed hs'
      have hlower :=
        X.lowerWindow_inCut_sum_le hdec S hclosed hs'
      have hcEq : I.c = I.e3 := by
        unfold K3Instance.c K3Instance.e2 K3Instance.e3
        rw [hm]
        norm_num
      have he1 : I.e1 = (I.q : ℝ) * I.c := rfl
      have he2 : I.e2 = I.c := rfl
      have hsumle :
          (∑ a ∈ inCut tail head S,
              (X.roundedAggregate a + X.lowerWindow a)) ≤
            (I.e1 * (if I.terminal 0 ∈ S then 1 else 0) +
              I.e2 * (if I.terminal 1 ∈ S then 1 else 0) +
              (if I.terminal 2 ∈ S then I.e3 else 0)) +
              I.rho2 *
                (if I.terminal 1 ∈ S then 1 else 0) := by
        rw [Finset.sum_add_distrib, hrounded]
        linarith
      have hextra :
          I.rho2 * (if I.terminal 1 ∈ S then 1 else 0) < I.c := by
        have hrho := I.rho2_lt_e3
        have hcpos : 0 < I.c := I.e2_pos
        rw [hcEq]
        split_ifs <;> nlinarith
      have hmass :
          (∑ a ∈ inCut tail head S,
              (X.roundedAggregate a + X.lowerWindow a)) <
            ((R + 1 : ℤ) : ℝ) * I.c := by
        calc
          (∑ a ∈ inCut tail head S,
              (X.roundedAggregate a + X.lowerWindow a)) ≤
              (I.e1 * (if I.terminal 0 ∈ S then 1 else 0) +
                I.e2 * (if I.terminal 1 ∈ S then 1 else 0) +
                (if I.terminal 2 ∈ S then I.e3 else 0)) +
                I.rho2 *
                  (if I.terminal 1 ∈ S then 1 else 0) := hsumle
          _ = (R : ℝ) * I.c +
              I.rho2 * (if I.terminal 1 ∈ S then 1 else 0) := by
            dsimp [R]
            rw [he1, he2, ← hcEq]
            push_cast
            split_ifs <;> ring
          _ < (R : ℝ) * I.c + I.c := by
            nlinarith [hextra]
          _ = ((R + 1 : ℤ) : ℝ) * I.c := by
            push_cast
            ring
      have hc : 0 < I.c := I.e2_pos
      have hsum' :
          ((∑ a ∈ inCut tail head S,
              X.undiscountedLower a : ℤ) : ℝ) <
            ((R + 1 : ℤ) : ℝ) := by
        calc
          ((∑ a ∈ inCut tail head S,
              X.undiscountedLower a : ℤ) : ℝ) <
              (∑ a ∈ inCut tail head S,
                (X.roundedAggregate a + X.lowerWindow a)) / I.c :=
            hsum
          _ < (((R + 1 : ℤ) : ℝ) * I.c) / I.c :=
            (div_lt_div_iff_of_pos_right hc).2 hmass
          _ = ((R + 1 : ℤ) : ℝ) := by field_simp
      have hint :
          (∑ a ∈ inCut tail head S, X.undiscountedLower a) < R + 1 := by
        exact_mod_cast hsum'
      omega
    · push Not at hsupport
      have hzero :
          ∑ a ∈ inCut tail head S, X.undiscountedLower a = 0 := by
        apply Finset.sum_eq_zero
        intro a ha
        exact hsupport a ha
      rw [hzero]
      exact hRnonneg

/-- **K02 / L1' (absorbed feasibility).** -/
theorem absorbedLowerSystem_feasible_m_eq_one
    (X : K3FractionalFlow tail head I)
    (hdec : ∀ i,
      PathDecomposition tail head I.source (I.terminal i)
        (I.demand i) (X.commodity i))
    (hm : I.m = 1) :
    ∃ n : A → ℤ,
      (∀ a, 0 ≤ n a ∧ X.undiscountedLower a ≤ n a) ∧
      ∀ v, div tail head n v = absorbedSupply tail head I v := by
  classical
  let upper : A → ExtendedUpper := fun _ => none
  have hvalid :
      ExtendedBoundsValid X.undiscountedLower upper := by
    intro a
    refine ⟨X.undiscountedLower_nonneg a, ?_⟩
    intro u hu
    simp [upper] at hu
  have hcut :
      ExtendedHoffmanCutCondition tail head
        X.undiscountedLower upper (absorbedSupply tail head I) := by
    intro S
    by_cases hout : (outCut tail head S).Nonempty
    · left
      obtain ⟨a, ha⟩ := hout
      exact ⟨a, ha, rfl⟩
    · right
      have hclosed : SuccessorClosed tail head S :=
        Finset.not_nonempty_iff_eq_empty.mp hout
      simp [upper]
      exact absorbedLower_successorClosed_cut X hdec hm S hclosed
  obtain ⟨n, hn⟩ :=
    extendedBoundedTransshipment_of_cut tail head
      hvalid
      (absorbedSupply_sum_zero (tail := tail) (head := head) (I := I))
      hcut
  refine ⟨n, ?_, hn.2⟩
  intro a
  exact ⟨(X.undiscountedLower_nonneg a).trans (hn.1 a).1,
    (hn.1 a).1⟩

/-- Integer terminal multiplicities of the absorbed carrier:
`q` units end at `t₁`, one at `t₂`, and one at `t₃`. -/
noncomputable def absorbedUnitDemand
    (I : K3Instance tail head) (i : Commodity3) : ℤ :=
  if i = 0 then I.q else 1

/-- The absorbed supply is exactly the finite multiflow balance for
`absorbedUnitDemand`, including coincident terminals. -/
theorem absorbedSupply_eq_intMultiflowBalance (v : V) :
    absorbedSupply tail head I v =
      intMultiflowBalance I.source I.terminal
        (absorbedUnitDemand I) v := by
  classical
  simp [absorbedSupply, absorbedUnitDemand, intMultiflowBalance,
    Fin.sum_univ_three, endpointBalance]
  ring

/-- Every absorbed unit multiplicity is strictly positive. -/
theorem absorbedUnitDemand_pos (i : Commodity3) :
    0 < absorbedUnitDemand I i := by
  classical
  unfold absorbedUnitDemand
  by_cases hi : i = 0
  · rw [if_pos hi]
    exact lt_of_lt_of_le Int.zero_lt_one I.one_le_q
  · simp [hi]

/-- Removing a `t₃` unit from the absorbed supply leaves the ordinary
lower-system supply. -/
theorem absorbedSupply_sub_third (v : V) :
    absorbedSupply tail head I v -
        endpointBalance I.source (I.terminal 2) 1 v =
      lowerSupply tail head I v := by
  classical
  unfold absorbedSupply lowerSupply endpointBalance
  split_ifs <;> omega

/-- Data produced by K02/L1': an absorbed integral carrier, a designated
third-terminal unit path, the residual carrier, and the exact hard lower
windows. -/
structure AbsorbedCarrierWitness
    (X : K3FractionalFlow tail head I) where
  absorbed : A → ℤ
  absorbed_nonneg : ∀ a, 0 ≤ absorbed a
  absorbed_lower : ∀ a, X.undiscountedLower a ≤ absorbed a
  absorbed_div :
    ∀ v, div tail head absorbed v = absorbedSupply tail head I v
  thirdPath : DirectedPath tail head I.source (I.terminal 2)
  thirdPath_positive : ∀ a ∈ thirdPath.arcs, 0 < absorbed a
  residual : A → ℤ
  residual_eq :
    residual = subtractPath tail head absorbed thirdPath
  residual_nonneg : ∀ a, 0 ≤ residual a
  residual_div :
    ∀ v, div tail head residual v = lowerSupply tail head I v
  hard_lower :
    ∀ a,
      X.roundedAggregate a + X.lowerWindow a - I.c ≤
        I.c * (residual a : ℝ) +
          I.e3 * (thirdPath.flow a : ℝ)

/-- An integer lower count dominates its defining real numerator after
multiplication by the positive carrier unit. -/
theorem undiscountedLower_mul_c_ge
    (X : K3FractionalFlow tail head I)
    {n : A → ℤ}
    (hn : ∀ a, X.undiscountedLower a ≤ n a)
    (a : A) :
    X.roundedAggregate a + X.lowerWindow a - I.c ≤
      I.c * (n a : ℝ) := by
  have hc : 0 < I.c := I.e2_pos
  have hnum :
      (X.roundedAggregate a + X.lowerWindow a - I.c) / I.c ≤
        (X.undiscountedLower a : ℝ) := by
    calc
      (X.roundedAggregate a + X.lowerWindow a - I.c) / I.c ≤
          max 0 (X.roundedAggregate a + X.lowerWindow a - I.c) / I.c := by
        gcongr
        exact le_max_right _ _
      _ ≤ (X.undiscountedLower a : ℝ) := by
        unfold K3FractionalFlow.undiscountedLower
        exact Int.le_ceil _
  have hlower :
      (X.undiscountedLower a : ℝ) ≤ (n a : ℝ) := by
    exact_mod_cast hn a
  have hdiv :
      (X.roundedAggregate a + X.lowerWindow a - I.c) / I.c ≤
        (n a : ℝ) :=
    hnum.trans hlower
  simpa [mul_comm] using (div_le_iff₀ hc).mp hdiv

/-- **K02 / L1' (designated-unit and hard-window form).**  This is the
graph-level theorem used downstream.  It does not assume a path as input:
the designated `t₃` unit is extracted from the integral absorbed carrier. -/
theorem exists_absorbedCarrierWitness
    (X : K3FractionalFlow tail head I)
    (hdec : ∀ i,
      PathDecomposition tail head I.source (I.terminal i)
        (I.demand i) (X.commodity i))
    (hm : I.m = 1) :
    Nonempty (AbsorbedCarrierWitness X) := by
  classical
  obtain ⟨tilde, htilde, htildeDiv⟩ :=
    absorbedLowerSystem_feasible_m_eq_one X hdec hm
  have hmulti :
      IntegralMultiflow tail head I.source I.terminal
        (absorbedUnitDemand I) tilde := by
    constructor
    · exact fun a => (htilde a).1
    · intro v
      rw [htildeDiv v, absorbedSupply_eq_intMultiflowBalance]
  obtain ⟨p3, hp3positive⟩ :=
    exists_positive_directedPath tail head I.dag
      (absorbedUnitDemand_pos (I := I)) I.terminal_ne_source hmulti 2
  let n : A → ℤ := subtractPath tail head tilde p3
  have hnnonneg : ∀ a, 0 ≤ n a :=
    fun a => subtractPath_nonneg tail head
      (fun e => (htilde e).1) p3 hp3positive a
  have hndiv :
      ∀ v, div tail head n v = lowerSupply tail head I v := by
    intro v
    dsimp [n]
    rw [div_subtractPath, htildeDiv,
      absorbedSupply_sub_third]
  have hcEq : I.c = I.e3 := by
    unfold K3Instance.c K3Instance.e2 K3Instance.e3
    rw [hm]
    norm_num
  have hhard :
      ∀ a,
        X.roundedAggregate a + X.lowerWindow a - I.c ≤
          I.c * (n a : ℝ) + I.e3 * (p3.flow a : ℝ) := by
    intro a
    have htildeWindow :=
      undiscountedLower_mul_c_ge X (fun e => (htilde e).2) a
    have hnEq :
        (n a : ℝ) =
          (tilde a : ℝ) - (p3.flow a : ℝ) := by
      dsimp [n, subtractPath]
      push_cast
      rfl
    rw [hnEq, ← hcEq]
    nlinarith
  exact ⟨
    { absorbed := tilde
      absorbed_nonneg := fun a => (htilde a).1
      absorbed_lower := fun a => (htilde a).2
      absorbed_div := htildeDiv
      thirdPath := p3
      thirdPath_positive := hp3positive
      residual := n
      residual_eq := rfl
      residual_nonneg := hnnonneg
      residual_div := hndiv
      hard_lower := hhard }⟩

end Msverify

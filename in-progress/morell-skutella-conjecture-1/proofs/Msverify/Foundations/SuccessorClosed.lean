/-
# SuccessorClosed.lean — completion of Stage 1 / F06

This file packages every clause of Lemma U.  The path-decomposition
interface remains an explicit hypothesis: no decomposition theorem is added
as an axiom.  In particular, the proof records the terminal-membership cases
needed to make both supply sums vanish.
-/
import Msverify.Foundations.FlowBasics

namespace Msverify

variable {V A : Type*} [Fintype V] [Fintype A]
variable [DecidableEq V] [DecidableEq A]
variable {tail head : A → V}
variable {I : K3Instance tail head}

/-- Every derived arc quantity asserted to vanish in Lemma U. -/
structure K3InCutZero
    (X : K3FractionalFlow tail head I)
    (p3 : DirectedPath tail head I.source (I.terminal 2))
    (a : A) : Prop where
  commodity_zero : ∀ i, X.commodity i a = 0
  normalized_zero : ∀ i, X.normalized i a = 0
  aggregate_zero : X.aggregate a = 0
  rounded_zero : X.roundedAggregate a = 0
  lower_window_zero : X.lowerWindow a = 0
  path3_zero : p3.flow a = 0
  discounted_load_zero : X.discountedLoad p3 a = 0
  undiscounted_lower_zero : X.undiscountedLower a = 0
  discounted_lower_zero : X.discountedLower p3 a = 0

/-- Full conclusion of Lemma U, including the explicitly enumerated terminal
placements and the two supply identities. -/
structure K3SuccessorClosedCertificate
    (X : K3FractionalFlow tail head I)
    (p3 : DirectedPath tail head I.source (I.terminal 2))
    (S : Finset V) : Prop where
  terminal_mem : ∀ i, I.terminal i ∈ S
  in_cut_zero :
    ∀ a ∈ inCut tail head S, K3InCutZero X p3 a
  lower_supply_sum_zero :
    ∑ v ∈ S, lowerSupply tail head I v = 0
  absorbed_supply_sum_zero :
    ∑ v ∈ S, absorbedSupply tail head I v = 0

/-- Positive path-decomposed demand forces its terminal to lie in every
successor-closed set containing the source. -/
theorem terminal_mem_of_positive_decomposition
    {s t : V} {value : ℝ} {flow : A → ℝ}
    (hvalue : 0 < value)
    (hdec : PathDecomposition tail head s t value flow)
    {S : Finset V} (hclosed : SuccessorClosed tail head S)
    (hs : s ∈ S) :
    t ∈ S := by
  obtain ⟨weight, _, hsum, _⟩ := hdec
  by_contra ht
  have hzero : ∑ p, weight p = 0 := by
    apply Finset.sum_eq_zero
    intro p _
    exfalso
    exact ht (p.terminal_mem_of_successorClosed hclosed hs)
  linarith

/-- Exact supply sum when the source and all three terminals lie in `S`. -/
theorem k3_supply_sums_zero
    (S : Finset V) (hs : I.source ∈ S)
    (ht : ∀ i, I.terminal i ∈ S) :
    (∑ v ∈ S, lowerSupply tail head I v = 0) ∧
      (∑ v ∈ S, absorbedSupply tail head I v = 0) := by
  classical
  constructor
  · unfold lowerSupply
    simp_rw [Finset.sum_sub_distrib]
    rw [Finset.sum_ite_eq', Finset.sum_ite_eq',
      Finset.sum_ite_eq']
    simp [hs, ht 0, ht 1]
  · unfold absorbedSupply
    simp_rw [Finset.sum_sub_distrib]
    rw [Finset.sum_ite_eq', Finset.sum_ite_eq',
      Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp [hs, ht 0, ht 1, ht 2]

/-- F06 / Lemma U in full.  F02 is visible as `hdec`; all other conclusions
are derived from the exact finite definitions. -/
theorem K3FractionalFlow.successor_closed_certificate
    (X : K3FractionalFlow tail head I)
    (hdec : ∀ i,
      PathDecomposition tail head I.source (I.terminal i)
        (I.demand i) (X.commodity i))
    (p3 : DirectedPath tail head I.source (I.terminal 2))
    (S : Finset V) (hclosed : SuccessorClosed tail head S)
    (hs : I.source ∈ S) :
    K3SuccessorClosedCertificate X p3 S := by
  have hterminal : ∀ i, I.terminal i ∈ S := by
    intro i
    exact terminal_mem_of_positive_decomposition
      (I.demand_pos i) (hdec i) hclosed hs
  have hsupply := k3_supply_sums_zero S hs hterminal
  refine
    { terminal_mem := hterminal
      in_cut_zero := ?_
      lower_supply_sum_zero := hsupply.1
      absorbed_supply_sum_zero := hsupply.2 }
  intro a ha
  have hcommodity : ∀ i, X.commodity i a = 0 := by
    intro i
    exact flow_zero_on_inCut_of_decomposition
      (tail := tail) (head := head) (hdec i) hclosed hs ha
  have hnormalized : ∀ i, X.normalized i a = 0 := by
    intro i
    rw [K3FractionalFlow.normalized, hcommodity i]
    simp
  have haggregate : X.aggregate a = 0 := by
    unfold K3FractionalFlow.aggregate
    apply Finset.sum_eq_zero
    intro i _
    exact hcommodity i
  have hrounded : X.roundedAggregate a = 0 := by
    unfold K3FractionalFlow.roundedAggregate
    rw [hnormalized 0, hnormalized 1, hcommodity 2]
    ring
  have hlower : X.lowerWindow a = 0 := by
    unfold K3FractionalFlow.lowerWindow
    rw [hnormalized 0, hnormalized 1]
    rw [max_eq_right]
    linarith [I.rho1_nonneg]
  have hpath : p3.flow a = 0 :=
    p3.flow_zero_on_inCut_of_successorClosed hclosed hs ha
  have hdiscounted : X.discountedLoad p3 a = 0 := by
    unfold K3FractionalFlow.discountedLoad
    rw [hrounded, hpath]
    ring
  have hundiscounted : X.undiscountedLower a = 0 := by
    unfold K3FractionalFlow.undiscountedLower
    rw [hrounded, hlower]
    have hc : 0 < I.c := by
      simpa [K3Instance.c] using I.e2_pos
    rw [max_eq_left (by linarith)]
    norm_num
  have hdiscountedLower : X.discountedLower p3 a = 0 := by
    unfold K3FractionalFlow.discountedLower
    rw [hdiscounted, hlower]
    have hc : 0 < I.c := by
      simpa [K3Instance.c] using I.e2_pos
    rw [max_eq_left (by linarith)]
    norm_num
  exact
    { commodity_zero := hcommodity
      normalized_zero := hnormalized
      aggregate_zero := haggregate
      rounded_zero := hrounded
      lower_window_zero := hlower
      path3_zero := hpath
      discounted_load_zero := hdiscounted
      undiscounted_lower_zero := hundiscounted
      discounted_lower_zero := hdiscountedLower }

end Msverify

/-
# WindowCutCertificates.lean — full graph-level H18/H21 certificates

The historical arithmetic arrays are not taken as hypotheses here.
This module constructs the ranked DAG and rational three-commodity flow,
derives the discounted integer windows, identifies the witness cut, and
proves the resulting integral-carrier infeasibility.
-/
import Msverify.K3.Core.SingleCap
import Msverify.K3.Historical.Counterexamples

namespace Msverify.K3.Historical.WindowCutCertificates.H18H21

noncomputable section

inductive Vertex
  | v0 | v2 | v3 | v4 | v5
  deriving DecidableEq, Fintype

inductive Arc
  | a0 | a1 | a2 | a3 | a4 | a5 | a6 | a7
  deriving DecidableEq, Fintype

open Vertex Arc

def tail : Arc → Vertex
  | a0 | a1 | a2 | a3 => v0
  | a4 | a5 => v2
  | a6 => v3
  | a7 => v4

def head : Arc → Vertex
  | a0 => v2
  | a1 | a4 => v3
  | a2 | a6 => v4
  | a3 | a5 | a7 => v5

def rank : Vertex → Nat
  | v0 => 0
  | v2 => 1
  | v3 => 2
  | v4 => 3
  | v5 => 4

lemma rank_step (z : Arc) : rank (tail z) < rank (head z) := by
  cases z <;> decide

theorem graph_is_acyclic : IsRankedDAG tail head := by
  exact ⟨rank, rank_step⟩

def terminal : Commodity3 → Vertex
  | ⟨0, _⟩ => v5
  | ⟨1, _⟩ => v2
  | ⟨2, _⟩ => v3

def demandZ : Commodity3 → ℤ
  | ⟨0, _⟩ => 45
  | ⟨1, _⟩ => 11
  | ⟨2, _⟩ => 6

def demand (i : Commodity3) : ℝ := demandZ i

def graphInstance : K3Instance tail head where
  source := v0
  terminal := terminal
  demand := demand
  dag := graph_is_acyclic
  terminal_ne_source := by
    intro i
    fin_cases i <;> decide
  demand_pos := by
    intro i
    fin_cases i <;> norm_num [demand, demandZ]
  demand_order₁₂ := by norm_num [demand, demandZ]
  demand_order₂₃ := by norm_num [demand, demandZ]

/-- Ten times the first commodity flow from the five displayed rational
path weights in H18. -/
def x1Z : Arc → ℤ
  | a0 => 215
  | a1 => 114
  | a2 => 107
  | a3 => 14
  | a4 => 174
  | a5 => 41
  | a6 => 288
  | a7 => 395

/-- Ten times the second commodity, which uses only `a0`. -/
def x2Z : Arc → ℤ
  | a0 => 110
  | _ => 0

/-- Ten times the third commodity: `1/10` on `a1` and `59/10` on
`a0,a4`. -/
def x3Z : Arc → ℤ
  | a0 | a4 => 59
  | a1 => 1
  | _ => 0

def commodityZ : Commodity3 → Arc → ℤ
  | ⟨0, _⟩ => x1Z
  | ⟨1, _⟩ => x2Z
  | ⟨2, _⟩ => x3Z

def commodity (i : Commodity3) (z : Arc) : ℝ :=
  (1 / 10 : ℝ) * commodityZ i z

theorem commodityZ_nonneg : ∀ i z, 0 ≤ commodityZ i z := by
  decide

theorem commodity_nonneg : ∀ i z, 0 ≤ commodity i z := by
  intro i z
  unfold commodity
  exact mul_nonneg (by norm_num)
    (by exact_mod_cast commodityZ_nonneg i z)

theorem commodityZ_divergence :
    ∀ i v,
      div tail head (commodityZ i) v =
        endpointBalance v0 (terminal i) (10 * demandZ i) v := by
  decide

theorem commodity_divergence :
    ∀ i v,
      div tail head (commodity i) v =
        realEndpointBalance v0 (terminal i) (demand i) v := by
  intro i v
  rw [show commodity i =
      fun z => (1 / 10 : ℝ) * (commodityZ i z : ℝ) by rfl]
  rw [div_const_mul, div_intCast, commodityZ_divergence]
  unfold endpointBalance realEndpointBalance demand
  split_ifs <;> push_cast <;> ring

def flow : K3FractionalFlow tail head graphInstance where
  commodity := commodity
  nonneg := commodity_nonneg
  divergence := commodity_divergence

abbrev ThirdPath :=
  DirectedPath tail head graphInstance.source (graphInstance.terminal 2)

/-- Along a ranked directed path, every used arc ends no later than the
terminal in the topological order. -/
lemma path_flow_eq_zero_of_terminal_rank_lt_head
    {s t : Vertex} (p : DirectedPath tail head s t) (z : Arc)
    (hgt : rank t < rank (head z)) :
    p.flow z = 0 := by
  rw [p.flow_eq_zero_iff_not_mem]
  intro hz
  have hchain :
      p.arcs.IsChain
        (fun a b => rank (head a) ≤ rank (head b)) :=
    p.chain.imp fun a b hab => by
      rw [hab]
      exact (rank_step b).le
  have hpw :
      p.arcs.Pairwise
        (fun a b => rank (head a) ≤ rank (head b)) :=
    List.isChain_iff_pairwise.mp hchain
  have hle := hpw.rel_getLast hz
  rw [p.end_eq] at hle
  omega

theorem third_path_zero_on_cut_arcs
    (p3 : ThirdPath) :
    p3.flow a2 = 0 ∧ p3.flow a6 = 0 ∧ p3.flow a7 = 0 := by
  constructor
  · exact path_flow_eq_zero_of_terminal_rank_lt_head p3 a2 (by decide)
  constructor
  · exact path_flow_eq_zero_of_terminal_rank_lt_head p3 a6 (by decide)
  · exact path_flow_eq_zero_of_terminal_rank_lt_head p3 a7 (by decide)

/-- The rounded aggregate is independently exposed so the certificate's
rational data can be audited without trusting the later floor/ceiling
calculations. -/
theorem rounded_aggregate_values :
    flow.roundedAggregate a0 = 959 / 30 ∧
    flow.roundedAggregate a1 = 537 / 50 ∧
    flow.roundedAggregate a2 = 749 / 75 ∧
    flow.roundedAggregate a3 = 98 / 75 ∧
    flow.roundedAggregate a4 = 1107 / 50 ∧
    flow.roundedAggregate a5 = 287 / 75 ∧
    flow.roundedAggregate a6 = 672 / 25 ∧
    flow.roundedAggregate a7 = 553 / 15 := by
  norm_num [K3FractionalFlow.roundedAggregate,
    K3FractionalFlow.normalized,
    flow, commodity, commodityZ, x1Z, x2Z, x3Z,
    graphInstance, demand, demandZ,
    K3Instance.e1, K3Instance.e2, K3Instance.m,
    K3Instance.q, K3Instance.d1, K3Instance.d2,
    K3Instance.d3]

/-- The three witness-cut window values, derived from the fractional
flow for every actual third path. -/
theorem exact_cut_window_values
    (p3 : ThirdPath) :
    flow.discountedUpper p3 a2 = 1 ∧
    flow.discountedUpper p3 a6 = 4 ∧
    flow.discountedLower p3 a7 = 6 := by
  have hz := third_path_zero_on_cut_arcs p3
  norm_num [K3FractionalFlow.discountedUpper,
    K3FractionalFlow.discountedLower,
    K3FractionalFlow.discountedLoad,
    K3FractionalFlow.roundedAggregate,
    K3FractionalFlow.normalized,
    K3FractionalFlow.upperWindow,
    K3FractionalFlow.lowerWindow,
    flow, commodity, commodityZ, x1Z, x2Z, x3Z,
    graphInstance, demand, demandZ,
    K3Instance.e1, K3Instance.e2, K3Instance.e3,
    K3Instance.c, K3Instance.m, K3Instance.q,
    K3Instance.d1, K3Instance.d2, K3Instance.d3,
    K3Instance.rho1, K3Instance.rho2,
    hz.1, hz.2.1, hz.2.2]

def witnessSet : Finset Vertex := {v0, v2, v3, v5}

theorem witness_cut_arcs :
    outCut tail head witnessSet = {a2, a6} ∧
    inCut tail head witnessSet = {a7} := by
  decide

theorem witness_supply :
    ∑ v ∈ witnessSet, lowerSupply tail head graphInstance v = 0 := by
  norm_num [witnessSet, lowerSupply, graphInstance,
    terminal, demand, demandZ,
    K3Instance.q, K3Instance.e1, K3Instance.e2,
    K3Instance.m, K3Instance.d1, K3Instance.d2,
    K3Instance.d3]
  decide

def witnessCapacity
    (p3 : ThirdPath) : ℤ :=
  (∑ z ∈ outCut tail head witnessSet,
      flow.discountedUpper p3 z) -
    ∑ z ∈ inCut tail head witnessSet,
      flow.discountedLower p3 z

def witnessDeficit
    (p3 : ThirdPath) : ℤ :=
  (∑ v ∈ witnessSet, lowerSupply tail head graphInstance v) -
    witnessCapacity p3

def repairableExits
    (p3 : ThirdPath) : Finset Arc :=
  (outCut tail head witnessSet).filter
    fun z => flow.discountedUpper p3 z = 0

/-- **H18 full graph-level refutation.**  Every actual third path has
deficit one at the witness cut and no outgoing zero-upper exit. -/
theorem alpha_prime_a_full_refutation
    (p3 : ThirdPath) :
    witnessCapacity p3 = -1 ∧
    witnessDeficit p3 = 1 ∧
    repairableExits p3 = ∅ ∧
    ((repairableExits p3).card : ℤ) < witnessDeficit p3 := by
  have hvalues := exact_cut_window_values p3
  have hcuts := witness_cut_arcs
  have hsupply := witness_supply
  constructor
  · simp [witnessCapacity, hcuts.1, hcuts.2,
      hvalues.1, hvalues.2.1, hvalues.2.2]
  constructor
  · simp [witnessDeficit, witnessCapacity, hsupply,
      hcuts.1, hcuts.2, hvalues.1, hvalues.2.1,
      hvalues.2.2]
  constructor
  · simp [repairableExits, hcuts.1,
      hvalues.1, hvalues.2.1]
  · simp [repairableExits, witnessDeficit, witnessCapacity,
      hsupply, hcuts.1, hcuts.2, hvalues.1,
      hvalues.2.1, hvalues.2.2]

/-- The necessary SL-2R carrier inequalities.  Its only upper relaxation over
the S* box is `upper := max discountedUpper 1`, exactly the historical
rule “an upper violation is allowed only while `n ≤ 1`.” -/
def CappedCarrierFeasible
    (p3 : ThirdPath) (n : Arc → ℤ) : Prop :=
  (∀ z, flow.discountedLower p3 z ≤ n z) ∧
  (∀ z, n z ≤ max (flow.discountedUpper p3 z) 1) ∧
  ∀ v,
    div tail head n v = lowerSupply tail head graphInstance v

theorem no_capped_carrier_feasible
    (p3 : ThirdPath) :
    ¬∃ n, CappedCarrierFeasible p3 n := by
  rintro ⟨n, hlo, hhi, hdiv⟩
  have hvalues := exact_cut_window_values p3
  have hcuts := witness_cut_arcs
  have hcross := crossing_identity tail head n witnessSet
  have hsum :
      (∑ v ∈ witnessSet, div tail head n v) =
        ∑ v ∈ witnessSet,
          lowerSupply tail head graphInstance v := by
    apply Finset.sum_congr rfl
    intro v _
    exact hdiv v
  rw [hsum, witness_supply, hcuts.1, hcuts.2] at hcross
  simp at hcross
  have h2 := hhi a2
  have h6 := hhi a6
  have h7 := hlo a7
  rw [hvalues.1] at h2
  rw [hvalues.2.1] at h6
  rw [hvalues.2.2] at h7
  norm_num at h2 h6
  omega

/-- Any strengthening of the capped system is infeasible on the same
certificate; instantiate `extra` with the additional SL-2R″ clauses. -/
theorem no_capped_carrier_strengthening
    (p3 : ThirdPath)
    (extra : (Arc → ℤ) → Prop) :
    ¬∃ n, CappedCarrierFeasible p3 n ∧ extra n := by
  rintro ⟨n, hn, _⟩
  exact no_capped_carrier_feasible p3 ⟨n, hn⟩

/-- **H21 full graph-level refutation of SL-2R and every stronger
SL-2R″ system.** -/
theorem sl2r_and_sl2rpp_full_refutation :
    IsRankedDAG tail head ∧
    (∀ p3 : ThirdPath,
      ¬∃ n, CappedCarrierFeasible p3 n) ∧
    (∀ p3 : ThirdPath,
      ∀ extra : (Arc → ℤ) → Prop,
        ¬∃ n, CappedCarrierFeasible p3 n ∧ extra n) :=
  ⟨graph_is_acyclic, no_capped_carrier_feasible,
    no_capped_carrier_strengthening⟩

end

end Msverify.K3.Historical.WindowCutCertificates.H18H21

/-
# HistoricalCounterexamples.lean — Stage 3 / K41--K42

This file gives literal finite refutations of the two historical inference
steps. ForcedFull.lean addresses the separate K44 claim.

* K41: a directed path can exit and re-enter a non-convex vertex set in a
  ranked DAG.  Thus exit plus re-entry does not create a directed cycle.
* K42: when `s,t₁,t₂` are inside a cut and only `t₃` is outside, the
  outgoing fractional mass can be exactly `d₃`, split over two thin exits.
  The historical all-three-demand exit-count bound therefore does not
  follow from the operative placement.
-/
import Msverify.K3.Core.AcyclicityShield

namespace Msverify.K3.CoreCounterexamples.K41

open Msverify.K3.CoreCounterexamples.K23
open Msverify.K3.CoreCounterexamples.K23.Vertex
open Msverify.K3.CoreCounterexamples.K23.Arc

/-- The exact antecedent used by the historical cycle step: a directed
`s`--`t₂` path exits the witness set on `su` and re-enters it on `ut2`. -/
def ExitAndReentry : Prop :=
  ∃ P : DirectedPath tail head s t2,
    outCut tail head witnessSet = {su} ∧
    inCut tail head witnessSet = {ut2} ∧
    P.flow su = 1 ∧
    P.flow ut2 = 1

/-- The historical implication specialized to its three-vertex witness:
exit and re-entry would force the graph not to be a ranked DAG. -/
def HistoricalCycleInference : Prop :=
  ExitAndReentry → ¬IsRankedDAG tail head

theorem exact_exit_and_reentry : ExitAndReentry := by
  exact ⟨path, witness_cuts.1, witness_cuts.2,
    path_exits_and_reenters.1, path_exits_and_reenters.2⟩

/-- **K41 exact refutation.**  The antecedent is true and the graph is a
ranked DAG, so the historical cycle implication is false.  This does not
decide the desired forced-full safety statement K44. -/
theorem historical_cycle_inference_is_false :
    IsRankedDAG tail head ∧ ¬HistoricalCycleInference := by
  refine ⟨graph_is_acyclic, ?_⟩
  intro h
  exact (h exact_exit_and_reentry) graph_is_acyclic

end Msverify.K3.CoreCounterexamples.K41

namespace Msverify.K3.CoreCounterexamples.K42

inductive Vertex
  | s | t1 | t2 | u1 | u2 | t3
  deriving DecidableEq, Fintype

inductive Arc
  | st1 | st2 | su1 | su2 | u1t3 | u2t3
  deriving DecidableEq, Fintype

open Vertex Arc

def tail : Arc → Vertex
  | st1 | st2 | su1 | su2 => s
  | u1t3 => u1
  | u2t3 => u2

def head : Arc → Vertex
  | st1 => t1
  | st2 => t2
  | su1 => u1
  | su2 => u2
  | u1t3 | u2t3 => t3

def rank : Vertex → Nat
  | s => 0
  | t1 | t2 | u1 | u2 => 1
  | t3 => 2

theorem graph_is_acyclic : IsRankedDAG tail head := by
  refine ⟨rank, ?_⟩
  intro a
  cases a <;> decide

def terminal : Commodity3 → Vertex
  | ⟨0, _⟩ => t1
  | ⟨1, _⟩ => t2
  | ⟨2, _⟩ => t3

/-- An open-regime `m=2` instance. -/
def demandZ : Commodity3 → ℤ
  | ⟨0, _⟩ => 7
  | ⟨1, _⟩ => 5
  | ⟨2, _⟩ => 2

def demand (i : Commodity3) : ℝ := demandZ i

def k3 : K3Instance tail head where
  source := s
  terminal := terminal
  demand := demand
  dag := graph_is_acyclic
  terminal_ne_source := by
    intro i
    fin_cases i <;> decide
  demand_pos := by
    intro i
    fin_cases i <;> norm_num [demand, demandZ]
  demand_order₁₂ := by
    change (5 : ℝ) ≤ 7
    norm_num
  demand_order₂₃ := by
    change (2 : ℝ) ≤ 5
    norm_num

/-- Commodity 1 terminates inside the cut. -/
def x1Z : Arc → ℤ
  | st1 => 7
  | _ => 0

/-- Commodity 2 also terminates inside the cut. -/
def x2Z : Arc → ℤ
  | st2 => 5
  | _ => 0

/-- Only commodity 3 crosses, split equally over two thin exits. -/
def x3Z : Arc → ℤ
  | su1 | su2 | u1t3 | u2t3 => 1
  | _ => 0

def commodityZ : Commodity3 → Arc → ℤ
  | ⟨0, _⟩ => x1Z
  | ⟨1, _⟩ => x2Z
  | ⟨2, _⟩ => x3Z

def commodity (i : Commodity3) (a : Arc) : ℝ := commodityZ i a

theorem commodityZ_nonneg : ∀ i a, 0 ≤ commodityZ i a := by
  decide +kernel

theorem commodityZ_divergence :
    ∀ i v,
      div tail head (commodityZ i) v =
        endpointBalance s (terminal i) (demandZ i) v := by
  decide +kernel

theorem commodity_nonneg : ∀ i a, 0 ≤ commodity i a := by
  intro i a
  change (0 : ℝ) ≤ (commodityZ i a : ℝ)
  exact_mod_cast commodityZ_nonneg i a

theorem commodity_divergence :
    ∀ i v,
      div tail head (commodity i) v =
        realEndpointBalance s (terminal i) (demand i) v := by
  intro i v
  change
    div tail head (fun a => (commodityZ i a : ℝ)) v =
      realEndpointBalance s (terminal i) (demandZ i : ℝ) v
  rw [div_intCast, commodityZ_divergence]
  unfold endpointBalance realEndpointBalance
  push_cast
  rfl

def flow : K3FractionalFlow tail head k3 where
  commodity := commodity
  nonneg := commodity_nonneg
  divergence := commodity_divergence

theorem regime_data :
    k3.OpenRegime ∧
    k3.m = 2 ∧
    k3.q = 1 ∧
    k3.e3 = 2 ∧
    (k3.d1 + k3.d2 + k3.d3) / k3.e3 = 7 := by
  norm_num [k3, demand, demandZ, K3Instance.OpenRegime,
    K3Instance.m, K3Instance.q, K3Instance.e1, K3Instance.e2,
    K3Instance.e3, K3Instance.d1, K3Instance.d2, K3Instance.d3,
    K3Instance.rho2]

/-- The operative set contains the source and the first two terminals,
but not the third terminal. -/
def witnessSet : Finset Vertex := {s, t1, t2}

theorem operative_placement :
    s ∈ witnessSet ∧
    t1 ∈ witnessSet ∧
    t2 ∈ witnessSet ∧
    t3 ∉ witnessSet := by
  decide

theorem witness_cuts :
    inCut tail head witnessSet = ∅ ∧
    outCut tail head witnessSet = {su1, su2} := by
  decide +kernel

theorem exit_aggregate_values :
    flow.aggregate su1 = 1 ∧
    flow.aggregate su2 = 1 := by
  constructor <;>
    unfold K3FractionalFlow.aggregate <;>
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ] <;>
    norm_num [flow, commodity, commodityZ, x1Z, x2Z, x3Z]

theorem exits_are_thin :
    ∀ a ∈ outCut tail head witnessSet, flow.Thin a := by
  intro a ha
  rw [witness_cuts.2] at ha
  have ha' : a = su1 ∨ a = su2 := by
    simpa [Finset.mem_insert, Finset.mem_singleton] using ha
  rcases ha' with rfl | rfl
  · unfold K3FractionalFlow.Thin
    rw [exit_aggregate_values.1]
    norm_num [k3, demand, demandZ, K3Instance.d3]
  · unfold K3FractionalFlow.Thin
    rw [exit_aggregate_values.2]
    norm_num [k3, demand, demandZ, K3Instance.d3]

/-- Exact placement-correct conservation: only `d₃=2` crosses the cut,
not the sum `d₁+d₂+d₃=14`. -/
theorem only_third_demand_crosses :
    (∑ a ∈ outCut tail head witnessSet, flow.aggregate a) = k3.d3 ∧
    (∑ a ∈ outCut tail head witnessSet, flow.aggregate a) <
      k3.d1 + k3.d2 + k3.d3 := by
  rw [witness_cuts.2]
  have hne : su1 ∉ ({su2} : Finset Arc) := by decide
  rw [Finset.sum_insert hne, Finset.sum_singleton]
  rw [exit_aggregate_values.1, exit_aggregate_values.2]
  constructor <;>
    norm_num [k3, demand, demandZ, K3Instance.d1,
      K3Instance.d2, K3Instance.d3]

/-- The false historical step, stated with exactly the assumptions it
used: source inside, third terminal outside, and every exit thin.  It
incorrectly concludes the all-three-demand exit-count lower bound. -/
def HistoricalPiEscapeCount : Prop :=
  s ∈ witnessSet →
  t3 ∉ witnessSet →
  (∀ a ∈ outCut tail head witnessSet, flow.Thin a) →
  (k3.d1 + k3.d2 + k3.d3) / k3.e3 ≤
    ((outCut tail head witnessSet).card : ℝ)

/-- **K42 exact refutation.**  There are exactly two thin exits, whereas
the historical bound demands at least seven.  The first two terminals are
inside, so conservation supplies only `d₃`.  This refutes the old count,
not the open `π`-thin-avoidance conclusion K43. -/
theorem historical_pi_escape_count_is_false :
    IsRankedDAG tail head ∧
    ¬HistoricalPiEscapeCount := by
  refine ⟨graph_is_acyclic, ?_⟩
  intro h
  have hbound :=
    h operative_placement.1 operative_placement.2.2.2 exits_are_thin
  rw [witness_cuts.2] at hbound
  have hcard : ({su1, su2} : Finset Arc).card = 2 := by decide
  rw [hcard] at hbound
  norm_num [k3, demand, demandZ, K3Instance.d1,
    K3Instance.d2, K3Instance.d3, K3Instance.e3] at hbound

end Msverify.K3.CoreCounterexamples.K42

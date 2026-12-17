/-
# AcyclicityShield.lean — Stage 3 / K22--K23

K22 is formalized only in its audited all-terminals-outside scope.  The
proof is pathwise: a simple source-to-outside-terminal path has zero
entering multiplicity when the set has a unique exit.

The final namespace gives the exact three-vertex K23 counterexample to
dropping the terminal-placement hypothesis.
-/
import Msverify.K3.Core.BridgeSafety

namespace Msverify

variable {V A : Type*} [Fintype V] [Fintype A]
variable [DecidableEq V] [DecidableEq A]
variable {tail head : A → V}
variable {I : K3Instance tail head}

/-- A simple path from a source inside a set to a terminal outside cannot
use an entering arc when the set has a unique exit.  This is the exact
pathwise acyclicity shield. -/
theorem DirectedPath.flow_zero_on_inCut_of_uniqueExit
    {s t : V}
    (P : DirectedPath tail head s t)
    (S : Finset V) (exit : A)
    (hout : outCut tail head S = {exit})
    (hs : s ∈ S) (ht : t ∉ S)
    {a : A} (ha : a ∈ inCut tail head S) :
    P.flow a = 0 := by
  have hcross := P.crossing_count S
  rw [hout] at hcross
  have hsingleton :
      P.arcCount ({exit} : Finset A) = P.flow exit := by
    simp [DirectedPath.arcCount]
  rw [hsingleton] at hcross
  simp [hs, ht] at hcross
  have hinNonneg :
      0 ≤ P.arcCount (inCut tail head S) :=
    P.arcCount_nonneg (inCut tail head S)
  have hexitLe := P.flow_le_one exit
  have hinZero :
      P.arcCount (inCut tail head S) = 0 := by
    omega
  have hsingle :
      P.flow a ≤ P.arcCount (inCut tail head S) := by
    unfold DirectedPath.arcCount
    exact Finset.single_le_sum
      (fun b _ => P.flow_nonneg b) ha
  have haNonneg := P.flow_nonneg a
  omega

/-- The pathwise shield transferred through an explicit F02
decomposition. -/
theorem flow_zero_on_inCut_of_uniqueExit_decomposition
    {s t : V} {value : ℝ} {flow : A → ℝ}
    (hdec : PathDecomposition tail head s t value flow)
    (S : Finset V) (exit : A)
    (hout : outCut tail head S = {exit})
    (hs : s ∈ S) (ht : t ∉ S)
    {a : A} (ha : a ∈ inCut tail head S) :
    flow a = 0 := by
  obtain ⟨weight, _, _, hreconstruct⟩ := hdec
  rw [hreconstruct]
  apply Finset.sum_eq_zero
  intro P _
  rw [P.flow_zero_on_inCut_of_uniqueExit S exit hout hs ht ha]
  ring

/-- Every derived quantity asserted to vanish in K22, plus the exact load
on the unique exit. -/
structure K3AcyclicityShieldCertificate
    (X : K3FractionalFlow tail head I)
    (P3 : DirectedPath tail head I.source (I.terminal 2))
    (S : Finset V) (exit : A) : Prop where
  in_cut_zero :
    ∀ a ∈ inCut tail head S, K3InCutZero X P3 a
  exit_load :
    X.aggregate exit = I.d1 + I.d2 + I.d3

/-- **K22 / ASH.**  In the all-terminals-outside scope, a unique-exit set
has zero incoming commodity/window/carrier data, and its unique exit bears
the entire three-commodity demand. -/
theorem K3FractionalFlow.acyclicityShield
    (X : K3FractionalFlow tail head I)
    (hdec : ∀ i,
      PathDecomposition tail head I.source (I.terminal i)
        (I.demand i) (X.commodity i))
    (P3 : DirectedPath tail head I.source (I.terminal 2))
    (S : Finset V) (exit : A)
    (hout : outCut tail head S = {exit})
    (hs : I.source ∈ S)
    (ht : ∀ i, I.terminal i ∉ S) :
    K3AcyclicityShieldCertificate X P3 S exit := by
  have hzero :
      ∀ a ∈ inCut tail head S, K3InCutZero X P3 a := by
    intro a ha
    have hcommodity : ∀ i, X.commodity i a = 0 := by
      intro i
      exact flow_zero_on_inCut_of_uniqueExit_decomposition
        (tail := tail) (head := head) (hdec i)
        S exit hout hs (ht i) ha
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
    have hpath :
        P3.flow a = 0 :=
      P3.flow_zero_on_inCut_of_uniqueExit
        S exit hout hs (ht 2) ha
    have hdiscounted : X.discountedLoad P3 a = 0 := by
      unfold K3FractionalFlow.discountedLoad
      rw [hrounded, hpath]
      ring
    have hundiscounted : X.undiscountedLower a = 0 := by
      unfold K3FractionalFlow.undiscountedLower
      rw [hrounded, hlower]
      have hc : 0 < I.c := I.e2_pos
      rw [max_eq_left (by linarith)]
      norm_num
    have hdiscountedLower : X.discountedLower P3 a = 0 := by
      unfold K3FractionalFlow.discountedLower
      rw [hdiscounted, hlower]
      have hc : 0 < I.c := I.e2_pos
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
  have hinAggregateZero :
      ∑ a ∈ inCut tail head S, X.aggregate a = 0 := by
    apply Finset.sum_eq_zero
    intro a ha
    exact (hzero a ha).aggregate_zero
  have houtside :
      outsideDemand I S = I.d1 + I.d2 + I.d3 := by
    unfold outsideDemand
    rw [Fin.sum_univ_three]
    simp [ht 0, ht 1, ht 2, K3Instance.d1,
      K3Instance.d2, K3Instance.d3]
  have hexit := uniqueExit_aggregate_eq X S exit hout hs
  rw [houtside, hinAggregateZero] at hexit
  exact
    { in_cut_zero := hzero
      exit_load := by linarith }

end Msverify

namespace Msverify.K3.CoreCounterexamples.K23

inductive Vertex
  | s | u | t2
  deriving DecidableEq, Fintype

inductive Arc
  | su | ut2
  deriving DecidableEq, Fintype

open Vertex Arc

def tail : Arc → Vertex
  | su => s
  | ut2 => u

def head : Arc → Vertex
  | su => u
  | ut2 => t2

def rank : Vertex → Nat
  | s => 0
  | u => 1
  | t2 => 2

theorem graph_is_acyclic :
    IsRankedDAG tail head := by
  refine ⟨rank, ?_⟩
  intro a
  cases a <;> decide

/-- The directed path exits `{s,t₂}` and then re-enters it. -/
def path : DirectedPath tail head s t2 where
  arcs := [su, ut2]
  arcs_ne_nil := by decide
  arc_nodup := by decide
  start_eq := rfl
  end_eq := rfl
  chain := by decide
  vertex_nodup := by decide

def witnessSet : Finset Vertex := {s, t2}

theorem witness_placements :
    s ∈ witnessSet ∧ t2 ∈ witnessSet ∧ u ∉ witnessSet := by
  decide

theorem witness_cuts :
    outCut tail head witnessSet = {su} ∧
      inCut tail head witnessSet = {ut2} := by
  decide +kernel

theorem path_exits_and_reenters :
    path.flow su = 1 ∧ path.flow ut2 = 1 := by
  decide +kernel

/-- The same path indicator is an exact unit `s`--`t₂` flow. -/
theorem path_divergence :
    ∀ v,
      div tail head path.flow v =
        endpointBalance s t2 1 v := by
  intro v
  exact path.div_flow tail head v

/-- **K23 exact refutation.**  A DAG, a source-inside unique-exit set, and
an inside terminal can have positive entering path flow. -/
theorem terminal_inside_generalization_is_false :
    IsRankedDAG tail head ∧
    s ∈ witnessSet ∧
    t2 ∈ witnessSet ∧
    outCut tail head witnessSet = {su} ∧
    inCut tail head witnessSet = {ut2} ∧
    path.flow ut2 = 1 := by
  exact ⟨graph_is_acyclic, witness_placements.1,
    witness_placements.2.1, witness_cuts.1,
    witness_cuts.2, path_exits_and_reenters.2⟩

end Msverify.K3.CoreCounterexamples.K23

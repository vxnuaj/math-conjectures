/-
# CapCounterexamples.lean — exact simultaneous-cap refutations

This file begins with the self-contained K38 / NEG-V1 certificate.  Its
integer scaling eliminates every rational denominator from the discovered
flow.  The graph, all three commodity divergences, the floor-chain data,
the seven mid exits, the eight entering lower counts, and the final cut
contradiction are checked inside Lean.

The certificate refutes only the simultaneous `q = 1`, `m ≥ 2` thin/mid
cap system.  It does not refute an individual cap, path selection,
Conjecture 1, or the k=3 statement.
-/
import Msverify.K3.Core.SimultaneousCaps

namespace Msverify.K3.CoreCounterexamples.K38

inductive Vertex
  | a0 | a1 | a2 | a3 | a4 | a5 | a6 | a7 | a8
  | u1 | u2 | u3 | u4 | u5 | u6 | u7
  | v1 | v2 | v3 | v4 | v5 | v6 | v7 | v8
  | t1 | t2 | t3
  deriving DecidableEq, Fintype

inductive Arc
  | a0u1 | v1a1 | a0a1
  | a1u2 | v2a2 | a1a2
  | a2u3 | v3a3 | a2a3
  | a3u4 | v4a4 | a3a4
  | a4u5 | v5a5 | a4a5
  | a5u6 | v6a6 | a5a6
  | a6u7 | v7a7 | a6a7
  | v8a8 | a7a8
  | u1v1 | u2v2 | u3v3
  | u1v4 | u2v4 | u4v4 | u4v5
  | u5v5 | u5v6 | u6v6 | u7v7
  | u3v8 | u4v8 | u6v8 | u7v8
  | a8t1 | a8t2 | a8t3
  deriving DecidableEq, Fintype

open Vertex Arc

def tail : Arc → Vertex
  | a0u1 | a0a1 => a0
  | v1a1 => v1
  | a1u2 | a1a2 => a1
  | v2a2 => v2
  | a2u3 | a2a3 => a2
  | v3a3 => v3
  | a3u4 | a3a4 => a3
  | v4a4 => v4
  | a4u5 | a4a5 => a4
  | v5a5 => v5
  | a5u6 | a5a6 => a5
  | v6a6 => v6
  | a6u7 | a6a7 => a6
  | v7a7 => v7
  | v8a8 => v8
  | a7a8 => a7
  | u1v1 | u1v4 => u1
  | u2v2 | u2v4 => u2
  | u3v3 | u3v8 => u3
  | u4v4 | u4v5 | u4v8 => u4
  | u5v5 | u5v6 => u5
  | u6v6 | u6v8 => u6
  | u7v7 | u7v8 => u7
  | a8t1 | a8t2 | a8t3 => a8

def head : Arc → Vertex
  | a0u1 => u1
  | v1a1 | a0a1 => a1
  | a1u2 => u2
  | v2a2 | a1a2 => a2
  | a2u3 => u3
  | v3a3 | a2a3 => a3
  | a3u4 => u4
  | v4a4 | a3a4 => a4
  | a4u5 => u5
  | v5a5 | a4a5 => a5
  | a5u6 => u6
  | v6a6 | a5a6 => a6
  | a6u7 => u7
  | v7a7 | a6a7 => a7
  | v8a8 | a7a8 => a8
  | u1v1 => v1
  | u2v2 => v2
  | u3v3 => v3
  | u1v4 | u2v4 | u4v4 => v4
  | u4v5 | u5v5 => v5
  | u5v6 | u6v6 => v6
  | u7v7 => v7
  | u3v8 | u4v8 | u6v8 | u7v8 => v8
  | a8t1 => t1
  | a8t2 => t2
  | a8t3 => t3

def rank : Vertex → Nat
  | a0 => 0
  | u1 => 1
  | v1 => 2
  | a1 => 3
  | u2 => 4
  | v2 => 5
  | a2 => 6
  | u3 => 7
  | v3 => 8
  | a3 => 9
  | u4 => 10
  | v4 => 11
  | a4 => 12
  | u5 => 13
  | v5 => 14
  | a5 => 15
  | u6 => 16
  | v6 => 17
  | a6 => 18
  | u7 => 19
  | v7 => 20
  | a7 => 21
  | v8 => 22
  | a8 => 23
  | t1 | t2 | t3 => 24

theorem graph_is_acyclic : IsRankedDAG tail head := by
  refine ⟨rank, ?_⟩
  intro a
  cases a <;> decide

def terminal : Commodity3 → Vertex
  | ⟨0, _⟩ => t1
  | ⟨1, _⟩ => t2
  | ⟨2, _⟩ => t3

/-- These are the rational witness demands `(1700,1700,600)` scaled by
`204`, the common denominator of every nonzero commodity load. -/
def demandZ : Commodity3 → ℤ
  | ⟨0, _⟩ => 346800
  | ⟨1, _⟩ => 346800
  | ⟨2, _⟩ => 122400

def demand (i : Commodity3) : ℝ := demandZ i

def k3 : K3Instance tail head where
  source := a0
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
    change (346800 : ℝ) ≤ 346800
    norm_num
  demand_order₂₃ := by
    change (122400 : ℝ) ≤ 346800
    norm_num

def x1Z : Arc → ℤ
  | a0u1 => 0
  | v1a1 => 0
  | a0a1 => 346800
  | a1u2 => 0
  | v2a2 => 0
  | a1a2 => 346800
  | a2u3 => 224196
  | v3a3 => 173689
  | a2a3 => 122604
  | a3u4 => 224196
  | v4a4 => 72675
  | a3a4 => 72097
  | a4u5 => 144772
  | v5a5 => 173689
  | a4a5 => 0
  | a5u6 => 129931
  | v6a6 => 0
  | a5a6 => 43758
  | a6u7 => 43758
  | v7a7 => 43758
  | a6a7 => 0
  | v8a8 => 303042
  | a7a8 => 43758
  | u1v1 => 0
  | u2v2 => 0
  | u3v3 => 173689
  | u1v4 => 0
  | u2v4 => 0
  | u4v4 => 72675
  | u4v5 => 28917
  | u5v5 => 144772
  | u5v6 => 0
  | u6v6 => 0
  | u7v7 => 43758
  | u3v8 => 50507
  | u4v8 => 122604
  | u6v8 => 129931
  | u7v8 => 0
  | a8t1 => 346800
  | a8t2 => 0
  | a8t3 => 0

def x2Z : Arc → ℤ
  | a0u1 => 224196
  | v1a1 => 173689
  | a0a1 => 122604
  | a1u2 => 224196
  | v2a2 => 173689
  | a1a2 => 72097
  | a2u3 => 0
  | v3a3 => 0
  | a2a3 => 245786
  | a3u4 => 0
  | v4a4 => 101014
  | a3a4 => 245786
  | a4u5 => 79424
  | v5a5 => 0
  | a4a5 => 267376
  | a5u6 => 94265
  | v6a6 => 173689
  | a5a6 => 173111
  | a6u7 => 195942
  | v7a7 => 195942
  | a6a7 => 150858
  | v8a8 => 0
  | a7a8 => 346800
  | u1v1 => 173689
  | u2v2 => 173689
  | u3v3 => 0
  | u1v4 => 50507
  | u2v4 => 50507
  | u4v4 => 0
  | u4v5 => 0
  | u5v5 => 0
  | u5v6 => 79424
  | u6v6 => 94265
  | u7v7 => 195942
  | u3v8 => 0
  | u4v8 => 0
  | u6v8 => 0
  | u7v8 => 0
  | a8t1 => 0
  | a8t2 => 346800
  | a8t3 => 0

def x3Z : Arc → ℤ
  | a0u1 => 122400
  | v1a1 => 122400
  | a0a1 => 0
  | a1u2 => 122400
  | v2a2 => 122400
  | a1a2 => 0
  | a2u3 => 122400
  | v3a3 => 122400
  | a2a3 => 0
  | a3u4 => 122400
  | v4a4 => 122400
  | a3a4 => 0
  | a4u5 => 122400
  | v5a5 => 122400
  | a4a5 => 0
  | a5u6 => 122400
  | v6a6 => 122400
  | a5a6 => 0
  | a6u7 => 106896
  | v7a7 => 75804
  | a6a7 => 15504
  | v8a8 => 31092
  | a7a8 => 91308
  | u1v1 => 122400
  | u2v2 => 122400
  | u3v3 => 122400
  | u1v4 => 0
  | u2v4 => 0
  | u4v4 => 122400
  | u4v5 => 0
  | u5v5 => 122400
  | u5v6 => 0
  | u6v6 => 122400
  | u7v7 => 75804
  | u3v8 => 0
  | u4v8 => 0
  | u6v8 => 0
  | u7v8 => 31092
  | a8t1 => 0
  | a8t2 => 0
  | a8t3 => 122400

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
        endpointBalance a0 (terminal i) (demandZ i) v := by
  decide +kernel

theorem commodity_nonneg : ∀ i a, 0 ≤ commodity i a := by
  intro i a
  change (0 : ℝ) ≤ (commodityZ i a : ℝ)
  exact_mod_cast commodityZ_nonneg i a

theorem commodity_divergence :
    ∀ i v,
      div tail head (commodity i) v =
        realEndpointBalance a0 (terminal i) (demand i) v := by
  intro i v
  change
    div tail head (fun a => (commodityZ i a : ℝ)) v =
      realEndpointBalance a0 (terminal i) (demandZ i : ℝ) v
  rw [div_intCast, commodityZ_divergence]
  unfold endpointBalance realEndpointBalance
  push_cast
  rfl

def flow : K3FractionalFlow tail head k3 where
  commodity := commodity
  nonneg := commodity_nonneg
  divergence := commodity_divergence

/-- Exact floor-chain parameters of the scaled certificate. -/
theorem regime_data :
    k3.m = 2 ∧
    k3.c = 244800 ∧
    k3.q = 1 ∧
    k3.rho1 = 102000 ∧
    k3.rho2 = 102000 := by
  norm_num [k3, demand, demandZ, K3Instance.m, K3Instance.c,
    K3Instance.e2, K3Instance.e3, K3Instance.d2, K3Instance.d3,
    K3Instance.q, K3Instance.e1, K3Instance.d1,
    K3Instance.rho1, K3Instance.rho2]

/-- The spine and all three terminals form the violated cut. -/
def witnessSet : Finset Vertex :=
  {a0, a1, a2, a3, a4, a5, a6, a7, a8, t1, t2, t3}

theorem witness_cut_arcs :
    inCut tail head witnessSet =
      {v1a1, v2a2, v3a3, v4a4, v5a5, v6a6, v7a7, v8a8} ∧
    outCut tail head witnessSet =
      {a0u1, a1u2, a2u3, a3u4, a4u5, a5u6, a6u7} := by
  decide +kernel

theorem source_and_terminals_inside :
    a0 ∈ witnessSet ∧ t1 ∈ witnessSet ∧
    t2 ∈ witnessSet ∧ t3 ∈ witnessSet := by
  decide

theorem aggregate_formula (a : Arc) :
    flow.aggregate a =
      (x1Z a : ℝ) + (x2Z a : ℝ) + (x3Z a : ℝ) := by
  unfold K3FractionalFlow.aggregate
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
  norm_num [flow, commodity, commodityZ]
  ring

theorem exit_a0u1_mid : flow.Mid a0u1 := by
  constructor <;> rw [aggregate_formula] <;>
    norm_num [k3, demand, demandZ, K3Instance.d2, K3Instance.d3,
      x1Z, x2Z, x3Z]

theorem exit_a1u2_mid : flow.Mid a1u2 := by
  constructor <;> rw [aggregate_formula] <;>
    norm_num [k3, demand, demandZ, K3Instance.d2, K3Instance.d3,
      x1Z, x2Z, x3Z]

theorem exit_a2u3_mid : flow.Mid a2u3 := by
  constructor <;> rw [aggregate_formula] <;>
    norm_num [k3, demand, demandZ, K3Instance.d2, K3Instance.d3,
      x1Z, x2Z, x3Z]

theorem exit_a3u4_mid : flow.Mid a3u4 := by
  constructor <;> rw [aggregate_formula] <;>
    norm_num [k3, demand, demandZ, K3Instance.d2, K3Instance.d3,
      x1Z, x2Z, x3Z]

theorem exit_a4u5_mid : flow.Mid a4u5 := by
  constructor <;> rw [aggregate_formula] <;>
    norm_num [k3, demand, demandZ, K3Instance.d2, K3Instance.d3,
      x1Z, x2Z, x3Z]

theorem exit_a5u6_mid : flow.Mid a5u6 := by
  constructor <;> rw [aggregate_formula] <;>
    norm_num [k3, demand, demandZ, K3Instance.d2, K3Instance.d3,
      x1Z, x2Z, x3Z]

theorem exit_a6u7_mid : flow.Mid a6u7 := by
  constructor <;> rw [aggregate_formula] <;>
    norm_num [k3, demand, demandZ, K3Instance.d2, K3Instance.d3,
      x1Z, x2Z, x3Z]

private theorem lower_count_eq_one (a : Arc)
    (ha :
      a = v1a1 ∨ a = v2a2 ∨ a = v3a3 ∨ a = v4a4 ∨
      a = v5a5 ∨ a = v6a6 ∨ a = v7a7 ∨ a = v8a8) :
    flow.undiscountedLower a = 1 := by
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [K3FractionalFlow.normalized,
      K3FractionalFlow.roundedAggregate,
      K3FractionalFlow.lowerWindow,
      K3FractionalFlow.undiscountedLower,
      flow, commodity, commodityZ, x1Z, x2Z, x3Z,
      k3, demand, demandZ,
      K3Instance.e1, K3Instance.e2, K3Instance.c,
      K3Instance.q, K3Instance.m, K3Instance.d1,
      K3Instance.d2, K3Instance.d3,
      K3Instance.rho1, K3Instance.rho2]

theorem lower_v1a1 : flow.undiscountedLower v1a1 = 1 :=
  lower_count_eq_one v1a1 (Or.inl rfl)

theorem lower_v2a2 : flow.undiscountedLower v2a2 = 1 :=
  lower_count_eq_one v2a2 (Or.inr (Or.inl rfl))

theorem lower_v3a3 : flow.undiscountedLower v3a3 = 1 :=
  lower_count_eq_one v3a3 (Or.inr (Or.inr (Or.inl rfl)))

theorem lower_v4a4 : flow.undiscountedLower v4a4 = 1 :=
  lower_count_eq_one v4a4
    (Or.inr (Or.inr (Or.inr (Or.inl rfl))))

theorem lower_v5a5 : flow.undiscountedLower v5a5 = 1 :=
  lower_count_eq_one v5a5
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))

theorem lower_v6a6 : flow.undiscountedLower v6a6 = 1 :=
  lower_count_eq_one v6a6
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))

theorem lower_v7a7 : flow.undiscountedLower v7a7 = 1 :=
  lower_count_eq_one v7a7
    (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))

theorem lower_v8a8 : flow.undiscountedLower v8a8 = 1 :=
  lower_count_eq_one v8a8
    (Or.inr
      (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))

theorem lower_supply_on_witness :
    ∑ v ∈ witnessSet, lowerSupply tail head k3 v = 0 := by
  unfold lowerSupply
  rw [regime_data.2.2.1]
  decide +kernel

theorem entering_lower_sum :
    ∑ a ∈ inCut tail head witnessSet, flow.undiscountedLower a = 8 := by
  rw [witness_cut_arcs.1]
  simp [lower_v1a1, lower_v2a2, lower_v3a3, lower_v4a4,
    lower_v5a5, lower_v6a6, lower_v7a7, lower_v8a8]

theorem outgoing_mid_cap_sum :
    ∑ _a ∈ outCut tail head witnessSet, k3.q = 7 := by
  rw [witness_cut_arcs.2, regime_data.2.2.1]
  decide

/-- The literal integer Hoffman inequality fails by one:
`0 + 8 > 7`. -/
theorem hoffman_violation :
    (∑ v ∈ witnessSet, lowerSupply tail head k3 v) +
        ∑ a ∈ inCut tail head witnessSet, flow.undiscountedLower a >
      ∑ _a ∈ outCut tail head witnessSet, k3.q := by
  rw [lower_supply_on_witness, entering_lower_sum, outgoing_mid_cap_sum]
  norm_num

/-- **K38 / NEG-V1 exact refutation.**  There is no ordinary carrier
above the hard lower windows that simultaneously obeys cap `q=1` on
every mid arc. -/
theorem negV1_infeasible :
    ¬Nonempty
      (SimultaneousCappedCarrier flow
        (lowerSupply tail head k3) 1 k3.q) := by
  rintro ⟨C⟩
  have hcross := crossing_identity tail head C.carrier witnessSet
  have hdivsum :
      (∑ v ∈ witnessSet, div tail head C.carrier v) = 0 := by
    calc
      (∑ v ∈ witnessSet, div tail head C.carrier v) =
          ∑ v ∈ witnessSet, lowerSupply tail head k3 v := by
        apply Finset.sum_congr rfl
        intro v _
        exact C.divergence v
      _ = 0 := lower_supply_on_witness
  rw [hdivsum, witness_cut_arcs.1, witness_cut_arcs.2] at hcross
  simp at hcross
  have h1 := C.lower v1a1
  have h2 := C.lower v2a2
  have h3 := C.lower v3a3
  have h4 := C.lower v4a4
  have h5 := C.lower v5a5
  have h6 := C.lower v6a6
  have h7 := C.lower v7a7
  have h8 := C.lower v8a8
  rw [lower_v1a1] at h1
  rw [lower_v2a2] at h2
  rw [lower_v3a3] at h3
  rw [lower_v4a4] at h4
  rw [lower_v5a5] at h5
  rw [lower_v6a6] at h6
  rw [lower_v7a7] at h7
  rw [lower_v8a8] at h8
  have hu1 := C.mid_cap a0u1 exit_a0u1_mid
  have hu2 := C.mid_cap a1u2 exit_a1u2_mid
  have hu3 := C.mid_cap a2u3 exit_a2u3_mid
  have hu4 := C.mid_cap a3u4 exit_a3u4_mid
  have hu5 := C.mid_cap a4u5 exit_a4u5_mid
  have hu6 := C.mid_cap a5u6 exit_a5u6_mid
  have hu7 := C.mid_cap a6u7 exit_a6u7_mid
  have hq : k3.q = 1 := regime_data.2.2.1
  omega

end Msverify.K3.CoreCounterexamples.K38

namespace Msverify.K3.CoreCounterexamples.K39

inductive Vertex
  | h0 | h1 | h2 | h3
  | b1 | b2 | o1 | o2
  | g10 | g11 | g20 | g21
  | t1 | t2 | t3
  deriving DecidableEq, Fintype

inductive Arc
  | h0h1 | h1h2 | h2h3
  | h0g10 | g10b1 | h0g11 | g11b1
  | b1o1 | o1h1 | b1b2
  | h1g20 | g20b2 | h1g21 | g21b2
  | b2o2 | o2h2
  | b2t2 | h3t1 | h3t3
  deriving DecidableEq, Fintype

open Vertex Arc

def tail : Arc → Vertex
  | h0h1 | h0g10 | h0g11 => h0
  | h1h2 | h1g20 | h1g21 => h1
  | h2h3 => h2
  | g10b1 => g10
  | g11b1 => g11
  | b1o1 | b1b2 => b1
  | o1h1 => o1
  | g20b2 => g20
  | g21b2 => g21
  | b2o2 | b2t2 => b2
  | o2h2 => o2
  | h3t1 | h3t3 => h3

def head : Arc → Vertex
  | h0h1 | o1h1 => h1
  | h1h2 | o2h2 => h2
  | h2h3 => h3
  | h0g10 => g10
  | g10b1 | g11b1 => b1
  | h0g11 => g11
  | b1o1 => o1
  | b1b2 | g20b2 | g21b2 => b2
  | h1g20 => g20
  | h1g21 => g21
  | b2o2 => o2
  | b2t2 => t2
  | h3t1 => t1
  | h3t3 => t3

def rank : Vertex → Nat
  | h0 => 0
  | g10 | g11 => 1
  | b1 => 2
  | o1 => 3
  | h1 => 4
  | g20 | g21 => 5
  | b2 => 6
  | o2 | t2 => 7
  | h2 => 8
  | h3 => 9
  | t1 | t3 => 10

theorem graph_is_acyclic : IsRankedDAG tail head := by
  refine ⟨rank, ?_⟩
  intro a
  cases a <;> decide

def terminal : Commodity3 → Vertex
  | ⟨0, _⟩ => t1
  | ⟨1, _⟩ => t2
  | ⟨2, _⟩ => t3

/-- The rational downstream-zigzag witness with demands `(12,11,6)` is
scaled by `150`, clearing every denominator. -/
def demandZ : Commodity3 → ℤ
  | ⟨0, _⟩ => 1800
  | ⟨1, _⟩ => 1650
  | ⟨2, _⟩ => 900

def demand (i : Commodity3) : ℝ := demandZ i

def k3 : K3Instance tail head where
  source := h0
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
    change (1650 : ℝ) ≤ 1800
    norm_num
  demand_order₂₃ := by
    change (900 : ℝ) ≤ 1650
    norm_num

def x1Z : Arc → ℤ
  | h0h1 => 0
  | h1h2 => 730
  | h2h3 => 1800
  | h0g10 | g10b1 => 0
  | h0g11 | g11b1 => 1800
  | b1o1 | o1h1 => 1800
  | b1b2 => 0
  | h1g20 | g20b2 => 0
  | h1g21 | g21b2 => 1070
  | b2o2 | o2h2 => 1070
  | b2t2 => 0
  | h3t1 => 1800
  | h3t3 => 0

def x2Z : Arc → ℤ
  | h0h1 => 1639
  | h1h2 | h2h3 => 0
  | h0g10 | g10b1 => 11
  | h0g11 | g11b1 => 0
  | b1o1 | o1h1 => 11
  | b1b2 => 0
  | h1g20 | g20b2 => 1650
  | h1g21 | g21b2 => 0
  | b2o2 | o2h2 => 0
  | b2t2 => 1650
  | h3t1 | h3t3 => 0

def x3Z : Arc → ℤ
  | h0h1 | h1h2 => 0
  | h2h3 => 900
  | h0g10 | g10b1 => 897
  | h0g11 | g11b1 => 3
  | b1o1 | o1h1 => 736
  | b1b2 => 164
  | h1g20 | g20b2 => 3
  | h1g21 | g21b2 => 733
  | b2o2 | o2h2 => 900
  | b2t2 | h3t1 => 0
  | h3t3 => 900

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
        endpointBalance h0 (terminal i) (demandZ i) v := by
  decide +kernel

theorem commodity_nonneg : ∀ i a, 0 ≤ commodity i a := by
  intro i a
  change (0 : ℝ) ≤ (commodityZ i a : ℝ)
  exact_mod_cast commodityZ_nonneg i a

theorem commodity_divergence :
    ∀ i v,
      div tail head (commodity i) v =
        realEndpointBalance h0 (terminal i) (demand i) v := by
  intro i v
  change
    div tail head (fun a => (commodityZ i a : ℝ)) v =
      realEndpointBalance h0 (terminal i) (demandZ i : ℝ) v
  rw [div_intCast, commodityZ_divergence]
  unfold endpointBalance realEndpointBalance
  push_cast
  rfl

def flow : K3FractionalFlow tail head k3 where
  commodity := commodity
  nonneg := commodity_nonneg
  divergence := commodity_divergence

theorem regime_data :
    k3.m = 1 ∧
    k3.c = 900 ∧
    k3.q = 2 ∧
    k3.rho1 = 0 ∧
    k3.rho2 = 750 := by
  norm_num [k3, demand, demandZ, K3Instance.m, K3Instance.c,
    K3Instance.e2, K3Instance.e3, K3Instance.d2, K3Instance.d3,
    K3Instance.q, K3Instance.e1, K3Instance.d1,
    K3Instance.rho1, K3Instance.rho2]

def witnessSet : Finset Vertex := {b1, b2, t2}

theorem witness_cut_arcs :
    inCut tail head witnessSet =
      {g10b1, g11b1, g20b2, g21b2} ∧
    outCut tail head witnessSet = {b1o1, b2o2} := by
  decide +kernel

theorem source_outside_only_second_terminal_inside :
    h0 ∉ witnessSet ∧ t1 ∉ witnessSet ∧
    t2 ∈ witnessSet ∧ t3 ∉ witnessSet := by
  decide

theorem aggregate_formula (a : Arc) :
    flow.aggregate a =
      (x1Z a : ℝ) + (x2Z a : ℝ) + (x3Z a : ℝ) := by
  unfold K3FractionalFlow.aggregate
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
  norm_num [flow, commodity, commodityZ]
  ring

/-- The S2X finite-cap class is the interval
`[d₃,d₂+d₃)`, wider than the ordinary `Mid` class. -/
def S2XCovered (a : Arc) : Prop :=
  k3.d3 ≤ flow.aggregate a ∧
    flow.aggregate a < k3.d2 + k3.d3

theorem exit_b1o1_covered : S2XCovered b1o1 := by
  constructor <;> rw [aggregate_formula] <;>
    norm_num [S2XCovered, k3, demand, demandZ,
      K3Instance.d2, K3Instance.d3, x1Z, x2Z, x3Z]

theorem exit_b2o2_covered : S2XCovered b2o2 := by
  constructor <;> rw [aggregate_formula] <;>
    norm_num [S2XCovered, k3, demand, demandZ,
      K3Instance.d2, K3Instance.d3, x1Z, x2Z, x3Z]

private theorem lower_count
    (a : Arc)
    (ha :
      a = g10b1 ∨ a = g11b1 ∨ a = g20b2 ∨ a = g21b2) :
    flow.undiscountedLower a =
      if a = g10b1 ∨ a = g20b2 then 1 else 2 := by
  rcases ha with rfl | rfl | rfl | rfl <;>
    norm_num [K3FractionalFlow.normalized,
      K3FractionalFlow.roundedAggregate,
      K3FractionalFlow.lowerWindow,
      K3FractionalFlow.undiscountedLower,
      flow, commodity, commodityZ, x1Z, x2Z, x3Z,
      k3, demand, demandZ,
      K3Instance.e1, K3Instance.e2, K3Instance.c,
      K3Instance.q, K3Instance.m, K3Instance.d1,
      K3Instance.d2, K3Instance.d3,
      K3Instance.rho1, K3Instance.rho2] <;>
    decide

theorem lower_g10b1 : flow.undiscountedLower g10b1 = 1 := by
  simpa using lower_count g10b1 (Or.inl rfl)

theorem lower_g11b1 : flow.undiscountedLower g11b1 = 2 := by
  simpa using lower_count g11b1 (Or.inr (Or.inl rfl))

theorem lower_g20b2 : flow.undiscountedLower g20b2 = 1 := by
  simpa using
    lower_count g20b2 (Or.inr (Or.inr (Or.inl rfl)))

theorem lower_g21b2 : flow.undiscountedLower g21b2 = 2 := by
  simpa using
    lower_count g21b2 (Or.inr (Or.inr (Or.inr rfl)))

theorem absorbed_supply_on_witness :
    ∑ v ∈ witnessSet, absorbedSupply tail head k3 v = -1 := by
  unfold absorbedSupply
  rw [regime_data.2.2.1]
  decide +kernel

theorem entering_lower_sum :
    ∑ a ∈ inCut tail head witnessSet, flow.undiscountedLower a = 6 := by
  rw [witness_cut_arcs.1]
  simp [lower_g10b1, lower_g11b1, lower_g20b2, lower_g21b2]

theorem outgoing_s2x_cap_sum :
    ∑ _a ∈ outCut tail head witnessSet, (2 : ℤ) = 4 := by
  rw [witness_cut_arcs.2]
  decide

/-- Exact carrier object asserted by the false S2X extension. -/
structure S2XCappedCarrier where
  carrier : Arc → ℤ
  nonneg : ∀ a, 0 ≤ carrier a
  lower : ∀ a, flow.undiscountedLower a ≤ carrier a
  thin_cap : ∀ a, flow.Thin a → carrier a ≤ 1
  covered_cap : ∀ a, S2XCovered a → carrier a ≤ 2
  divergence :
    ∀ v, div tail head carrier v = absorbedSupply tail head k3 v

/-- Literal S2X Hoffman failure:
`-1 + 6 > 2+2`. -/
theorem hoffman_violation :
    (∑ v ∈ witnessSet, absorbedSupply tail head k3 v) +
        ∑ a ∈ inCut tail head witnessSet, flow.undiscountedLower a >
      ∑ _a ∈ outCut tail head witnessSet, (2 : ℤ) := by
  rw [absorbed_supply_on_witness, entering_lower_sum,
    outgoing_s2x_cap_sum]
  norm_num

/-- **K39 exact refutation.**  S2X need not be feasible when
`m=1` and `q≥2`. -/
theorem s2x_infeasible : ¬Nonempty S2XCappedCarrier := by
  rintro ⟨C⟩
  have hcross := crossing_identity tail head C.carrier witnessSet
  have hdivsum :
      (∑ v ∈ witnessSet, div tail head C.carrier v) = -1 := by
    calc
      (∑ v ∈ witnessSet, div tail head C.carrier v) =
          ∑ v ∈ witnessSet, absorbedSupply tail head k3 v := by
        apply Finset.sum_congr rfl
        intro v _
        exact C.divergence v
      _ = -1 := absorbed_supply_on_witness
  rw [hdivsum, witness_cut_arcs.1, witness_cut_arcs.2] at hcross
  simp at hcross
  have h1 := C.lower g10b1
  have h2 := C.lower g11b1
  have h3 := C.lower g20b2
  have h4 := C.lower g21b2
  rw [lower_g10b1] at h1
  rw [lower_g11b1] at h2
  rw [lower_g20b2] at h3
  rw [lower_g21b2] at h4
  have hu1 := C.covered_cap b1o1 exit_b1o1_covered
  have hu2 := C.covered_cap b2o2 exit_b2o2_covered
  omega

theorem s2x_m1_q_ge_two_claim_is_false :
    k3.m = 1 ∧ 2 ≤ k3.q ∧ ¬Nonempty S2XCappedCarrier := by
  refine ⟨regime_data.1, ?_, s2x_infeasible⟩
  rw [regime_data.2.2.1]

end Msverify.K3.CoreCounterexamples.K39

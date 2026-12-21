/-
# Counterexamples.lean — exact finite Stage 3 refutations

The first certificate formalizes K05 in its corrected scope.  The capped
arc has aggregate load 8 for demands (12,11,6), hence is a *mid* arc and
not a thin arc.  The certificate refutes the historical per-mid-arc unit
cap (forced-pairing exclusion); it does not refute thin-cap feasibility.
-/
import Msverify.K3.Core.SingleCap

namespace Msverify.K3.CoreCounterexamples.K05

inductive Vertex
  | s | h1 | h2 | g | b | o | t1 | t2 | t3
  deriving DecidableEq, Fintype

inductive Arc
  | sh1 | h1h2 | sg | gb | bo | oh1 | bt2 | h2t1 | h2t3
  deriving DecidableEq, Fintype

open Vertex Arc

def tail : Arc → Vertex
  | sh1 | sg => s
  | h1h2 => h1
  | gb => g
  | bo | bt2 => b
  | oh1 => o
  | h2t1 | h2t3 => h2

def head : Arc → Vertex
  | sh1 | oh1 => h1
  | h1h2 => h2
  | sg => g
  | gb => b
  | bo => o
  | bt2 => t2
  | h2t1 => t1
  | h2t3 => t3

def rank : Vertex → Nat
  | s => 0
  | g => 1
  | b => 2
  | o | t2 => 3
  | h1 => 4
  | h2 => 5
  | t1 | t3 => 6

theorem graph_is_acyclic : IsRankedDAG tail head := by
  refine ⟨rank, ?_⟩
  intro a
  cases a <;> decide

def terminal : Commodity3 → Vertex
  | ⟨0, _⟩ => t1
  | ⟨1, _⟩ => t2
  | ⟨2, _⟩ => t3

def demandZ : Commodity3 → ℤ
  | ⟨0, _⟩ => 12
  | ⟨1, _⟩ => 11
  | ⟨2, _⟩ => 6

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
    change (11 : ℝ) ≤ 12
    norm_num
  demand_order₂₃ := by
    change (6 : ℝ) ≤ 11
    norm_num

/-- Commodity 1 sends eight units through the `b` excursion and four
directly through `s→h1`. -/
def x1Z : Arc → ℤ
  | sh1 => 4
  | h1h2 => 12
  | sg | gb | bo | oh1 => 8
  | bt2 => 0
  | h2t1 => 12
  | h2t3 => 0

/-- Commodity 2 sends all eleven units to the inside terminal `t2`. -/
def x2Z : Arc → ℤ
  | sg | gb | bt2 => 11
  | _ => 0

/-- Commodity 3 takes the direct outside path. -/
def x3Z : Arc → ℤ
  | sh1 | h1h2 | h2t3 => 6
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

/-- The exact open-regime chain data are `m=1`, `c=6`, `q=2`,
`ρ₁=0`, and `ρ₂=5>c/2`. -/
theorem regime_data :
    k3.m = 1 ∧
    k3.c = 6 ∧
    k3.q = 2 ∧
    k3.rho1 = 0 ∧
    k3.rho2 = 5 ∧
    k3.c / 2 < k3.rho2 := by
  norm_num [k3, demand, demandZ, K3Instance.m, K3Instance.c,
    K3Instance.e2, K3Instance.e3, K3Instance.d2, K3Instance.d3,
    K3Instance.q, K3Instance.e1, K3Instance.d1,
    K3Instance.rho1, K3Instance.rho2]

/-- The witness cut contains only `b` and the inside terminal `t2`. -/
def witnessSet : Finset Vertex := {b, t2}

theorem witness_cut_arcs :
    inCut tail head witnessSet = {gb} ∧
    outCut tail head witnessSet = {bo} := by
  decide +kernel

theorem source_out_terminal2_in :
    s ∉ witnessSet ∧ t2 ∈ witnessSet ∧
    t1 ∉ witnessSet ∧ t3 ∉ witnessSet := by
  decide

/-- The designated arc is genuinely mid: its load is 8, between 6 and 11.
This is the formal guard against misreporting the certificate as thin. -/
theorem capped_arc_is_mid_not_thin :
    flow.aggregate bo = 8 ∧
    k3.d3 = 6 ∧
    k3.d2 = 11 ∧
    k3.d3 ≤ flow.aggregate bo ∧
    flow.aggregate bo < k3.d2 ∧
    ¬ flow.Thin bo := by
  have haggregate : flow.aggregate bo = 8 := by
    unfold K3FractionalFlow.aggregate
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
    norm_num [flow, commodity, commodityZ, x1Z, x2Z, x3Z]
  refine ⟨haggregate, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [k3, demand, demandZ, K3Instance.d3]
  · norm_num [k3, demand, demandZ, K3Instance.d2]
  · rw [haggregate]
    norm_num [k3, demand, demandZ, K3Instance.d3]
  · rw [haggregate]
    norm_num [k3, demand, demandZ, K3Instance.d2]
  · unfold K3FractionalFlow.Thin
    rw [haggregate]
    norm_num [k3, demand, demandZ, K3Instance.d3]

/-- On the sole entering arc,
`p₁=2/3`, `p₂=1`, `x'=14`, `ℓ=5`, so
`n⁰_lo=⌈(14+5−6)/6⌉=3`. -/
theorem entering_lower_count :
    flow.normalized 0 gb = 2 / 3 ∧
    flow.normalized 1 gb = 1 ∧
    flow.roundedAggregate gb = 14 ∧
    flow.lowerWindow gb = 5 ∧
    flow.undiscountedLower gb = 3 := by
  norm_num [K3FractionalFlow.normalized,
    K3FractionalFlow.roundedAggregate,
    K3FractionalFlow.lowerWindow,
    K3FractionalFlow.undiscountedLower,
    flow, commodity, commodityZ, x1Z, x2Z, x3Z, k3, demand, demandZ,
    K3Instance.e1, K3Instance.e2, K3Instance.c,
    K3Instance.q, K3Instance.m, K3Instance.d1,
    K3Instance.d2, K3Instance.d3,
    K3Instance.rho1, K3Instance.rho2]

theorem absorbed_supply_on_witness :
    ∑ v ∈ witnessSet, absorbedSupply tail head k3 v = -1 := by
  unfold absorbedSupply
  rw [regime_data.2.2.1]
  decide +kernel

/-- Exact feasibility predicate for the historical extra unit cap at the
mid arc `bo`. -/
def MidUnitCapFeasible : Prop :=
  ∃ n : Arc → ℤ,
    (∀ a, flow.undiscountedLower a ≤ n a) ∧
    n bo ≤ 1 ∧
    ∀ v, div tail head n v = absorbedSupply tail head k3 v

/-- **K05 exact refutation.** The cut has
`b̃(S)+n⁰_lo(δ⁻S)=-1+3=2>1=u(δ⁺S)`, so no carrier satisfying the lower
windows can obey the extra unit cap at the mid exit. -/
theorem mid_unit_cap_infeasible : ¬ MidUnitCapFeasible := by
  rintro ⟨n, hlower, hcap, hdiv⟩
  have hcross := crossing_identity tail head n witnessSet
  have hdivsum :
      (∑ v ∈ witnessSet, div tail head n v) = -1 := by
    calc
      (∑ v ∈ witnessSet, div tail head n v) =
          ∑ v ∈ witnessSet, absorbedSupply tail head k3 v := by
        apply Finset.sum_congr rfl
        intro v _
        exact hdiv v
      _ = -1 := absorbed_supply_on_witness
  obtain ⟨hin, hout⟩ := witness_cut_arcs
  rw [hdivsum, hin, hout] at hcross
  simp only [Finset.sum_singleton] at hcross
  have hentry := hlower gb
  rw [entering_lower_count.2.2.2.2] at hentry
  omega

/-- Literal integer Hoffman violation carried by the certificate. -/
theorem hoffman_violation :
    (∑ v ∈ witnessSet, absorbedSupply tail head k3 v) +
        ∑ a ∈ inCut tail head witnessSet, flow.undiscountedLower a >
      (1 : ℤ) := by
  rw [absorbed_supply_on_witness, witness_cut_arcs.1]
  simp [entering_lower_count.2.2.2.2]

end Msverify.K3.CoreCounterexamples.K05

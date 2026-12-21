/-
# GraphCertificates.lean — full graph-level H04/H06/H07/H16 certificates

The arithmetic-only declarations in `Counterexamples.lean` are useful
small kernels.  This module additionally checks the graphs, fractional
multiflows, actual paths, route mixtures, and routings needed for the
full H04, H06, H07, and H16 refutations. H04 includes exhaustive
actual-path classification and the quantified single-commodity-move
hypotheses.
-/
import Msverify.K3.Historical.Counterexamples

namespace Msverify.K3.Historical.GraphCertificates

noncomputable section

namespace H04

open Msverify.K3.Historical.Counterexamples.H04
open Msverify.K3.Historical.Counterexamples.H04.Vertex
open Msverify.K3.Historical.Counterexamples.H04.Arc

lemma rank_step (a : Arc) :
    (rank (head a) : ℤ) = (rank (tail a) : ℤ) + 1 := by
  cases a <;> norm_num [rank, tail, head]

lemma rank_chain_length (arcs : List Arc) (hne : arcs ≠ [])
    (hchain : arcs.IsChain (fun a b => head a = tail b)) :
    (rank (head (arcs.getLast hne)) : ℤ) -
      (rank (tail (arcs.head hne)) : ℤ) = arcs.length := by
  induction arcs using List.twoStepInduction with
  | nil => exact (hne rfl).elim
  | singleton a =>
      have h := rank_step a
      simp only [List.getLast_singleton, List.head_cons,
        List.length_singleton]
      omega
  | cons_cons a b rest _ ih_cons =>
      have hab : head a = tail b := hchain.rel
      have htail :
          (b :: rest).IsChain (fun a b => head a = tail b) :=
        hchain.tail
      have hrestne : b :: rest ≠ [] := by simp
      have hi := ih_cons b hrestne htail
      rw [List.getLast_cons_cons, List.head_cons]
      rw [List.head_cons] at hi
      have ha := rank_step a
      rw [hab] at ha
      norm_num at hi ⊢
      omega

theorem path_length_t1
    (p : DirectedPath tail head s t1) : p.arcs.length = 4 := by
  have h := rank_chain_length p.arcs p.arcs_ne_nil p.chain
  rw [p.start_eq, p.end_eq] at h
  norm_num [rank] at h ⊢
  omega

theorem path_length_t2
    (p : DirectedPath tail head s t2) : p.arcs.length = 4 := by
  have h := rank_chain_length p.arcs p.arcs_ne_nil p.chain
  rw [p.start_eq, p.end_eq] at h
  norm_num [rank] at h ⊢
  omega

lemma tail_source_iff (a : Arc) :
    tail a = s ↔ a = a0 ∨ a = a1 := by
  cases a <;> simp [tail]

lemma tail_A_iff (a : Arc) : tail a = A ↔ a = a2 := by
  cases a <;> simp [tail]

lemma tail_B_iff (a : Arc) :
    tail a = B ↔ a = a3 ∨ a = a4 := by
  cases a <;> simp [tail]

lemma tail_C_iff (a : Arc) :
    tail a = C ↔ a = a5 ∨ a = a6 := by
  cases a <;> simp [tail]

lemma tail_D_iff (a : Arc) :
    tail a = D ↔ a = a7 ∨ a = a8 := by
  cases a <;> simp [tail]

lemma E_to_t1_iff (a : Arc) :
    tail a = E ∧ head a = t1 ↔ a = a10 := by
  cases a <;> simp [tail, head]

lemma F_to_t1_iff (a : Arc) :
    tail a = F ∧ head a = t1 ↔ a = a11 := by
  cases a <;> simp [tail, head]

lemma E_to_t2_iff (a : Arc) :
    tail a = E ∧ head a = t2 ↔ a = a9 := by
  cases a <;> simp [tail, head]

/-- Exhaustive list of the actual directed `s`--`t₁` paths. -/
theorem path1_lists (p : DirectedPath tail head s t1) :
    p.arcs = [a0, a2, a7, a10] ∨
    p.arcs = [a0, a2, a8, a11] ∨
    p.arcs = [a1, a3, a7, a10] ∨
    p.arcs = [a1, a3, a8, a11] ∨
    p.arcs = [a1, a4, a5, a11] ∨
    p.arcs = [a1, a4, a6, a10] := by
  have hlen := path_length_t1 p
  rcases p with ⟨arcs, hne, hnodup, hs, he, hc, hv⟩
  change arcs.length = 4 at hlen
  obtain ⟨a, b, c, d, hlist⟩ := List.length_eq_four.mp hlen
  subst arcs
  simp only [List.head_cons, List.getLast_cons_cons,
    List.getLast_singleton] at hs he
  simp only [List.isChain_cons_cons, List.isChain_singleton,
    and_true] at hc
  rcases hc with ⟨hab, hbc, hcd⟩
  rcases (tail_source_iff a).mp hs with rfl | rfl
  · have hb : b = a2 :=
      (tail_A_iff b).mp (by simpa [head] using hab.symm)
    subst b
    rcases (tail_D_iff c).mp
        (by simpa [head] using hbc.symm) with rfl | rfl
    · have hd : d = a10 := (E_to_t1_iff d).mp
          ⟨by simpa [head] using hcd.symm, he⟩
      subst d
      exact Or.inl rfl
    · have hd : d = a11 := (F_to_t1_iff d).mp
          ⟨by simpa [head] using hcd.symm, he⟩
      subst d
      exact Or.inr (Or.inl rfl)
  · rcases (tail_B_iff b).mp
        (by simpa [head] using hab.symm) with rfl | rfl
    · rcases (tail_D_iff c).mp
          (by simpa [head] using hbc.symm) with rfl | rfl
      · have hd : d = a10 := (E_to_t1_iff d).mp
            ⟨by simpa [head] using hcd.symm, he⟩
        subst d
        exact Or.inr (Or.inr (Or.inl rfl))
      · have hd : d = a11 := (F_to_t1_iff d).mp
            ⟨by simpa [head] using hcd.symm, he⟩
        subst d
        exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · rcases (tail_C_iff c).mp
          (by simpa [head] using hbc.symm) with rfl | rfl
      · have hd : d = a11 := (F_to_t1_iff d).mp
            ⟨by simpa [head] using hcd.symm, he⟩
        subst d
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · have hd : d = a10 := (E_to_t1_iff d).mp
            ⟨by simpa [head] using hcd.symm, he⟩
        subst d
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))

/-- Exhaustive list of the actual directed `s`--`t₂` paths. -/
theorem path2_lists (p : DirectedPath tail head s t2) :
    p.arcs = [a0, a2, a7, a9] ∨
    p.arcs = [a1, a3, a7, a9] ∨
    p.arcs = [a1, a4, a6, a9] := by
  have hlen := path_length_t2 p
  rcases p with ⟨arcs, hne, hnodup, hs, he, hc, hv⟩
  change arcs.length = 4 at hlen
  obtain ⟨a, b, c, d, hlist⟩ := List.length_eq_four.mp hlen
  subst arcs
  simp only [List.head_cons, List.getLast_cons_cons,
    List.getLast_singleton] at hs he
  simp only [List.isChain_cons_cons, List.isChain_singleton,
    and_true] at hc
  rcases hc with ⟨hab, hbc, hcd⟩
  rcases (tail_source_iff a).mp hs with rfl | rfl
  · have hb : b = a2 :=
      (tail_A_iff b).mp (by simpa [head] using hab.symm)
    subst b
    have hc' : c = a7 := by
      rcases (tail_D_iff c).mp
          (by simpa [head] using hbc.symm) with rfl | rfl
      · rfl
      · have ht : tail d = F := by
          simpa [head] using hcd.symm
        cases d <;> simp [tail, head] at ht he
    subst c
    have hd : d = a9 := (E_to_t2_iff d).mp
      ⟨by simpa [head] using hcd.symm, he⟩
    subst d
    exact Or.inl rfl
  · rcases (tail_B_iff b).mp
        (by simpa [head] using hab.symm) with rfl | rfl
    · have hc' : c = a7 := by
        rcases (tail_D_iff c).mp
            (by simpa [head] using hbc.symm) with rfl | rfl
        · rfl
        · have ht : tail d = F := by
            simpa [head] using hcd.symm
          cases d <;> simp [tail, head] at ht he
      subst c
      have hd : d = a9 := (E_to_t2_iff d).mp
        ⟨by simpa [head] using hcd.symm, he⟩
      subst d
      exact Or.inr (Or.inl rfl)
    · have hc' : c = a6 := by
        rcases (tail_C_iff c).mp
            (by simpa [head] using hbc.symm) with rfl | rfl
        · have ht : tail d = F := by
            simpa [head] using hcd.symm
          cases d <;> simp [tail, head] at ht he
        · rfl
      subst c
      have hd : d = a9 := (E_to_t2_iff d).mp
        ⟨by simpa [head] using hcd.symm, he⟩
      subst d
      exact Or.inr (Or.inr rfl)

def currentPath1 : DirectedPath tail head s t1 where
  arcs := [a1, a4, a5, a11]
  arcs_ne_nil := by simp
  arc_nodup := by decide
  start_eq := by rfl
  end_eq := by rfl
  chain := by simp [tail, head]
  vertex_nodup := by decide

def currentPath2 : DirectedPath tail head s t2 where
  arcs := [a0, a2, a7, a9]
  arcs_ne_nil := by simp
  arc_nodup := by decide
  start_eq := by rfl
  end_eq := by rfl
  chain := by simp [tail, head]
  vertex_nodup := by decide

def actualLoad
    (p1 : DirectedPath tail head s t1)
    (p2 : DirectedPath tail head s t2) (a : Arc) : ℝ :=
  7 * (p1.flow a : ℝ) + 7 * (p2.flow a : ℝ)

def actualPotential
    (p1 : DirectedPath tail head s t1)
    (p2 : DirectedPath tail head s t2) : ℝ :=
  ∑ a, (actualLoad p1 p2 a - x a) ^ 2

private theorem sum_arc (f : Arc → ℝ) :
    (∑ a, f a) =
      f a0 + f a1 + f a2 + f a3 + f a4 + f a5 +
      f a6 + f a7 + f a8 + f a9 + f a10 + f a11 := by
  rw [show (Finset.univ : Finset Arc) =
      {a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11} by
        decide]
  simp
  ring

theorem every_actual_first_move_increases :
    ∀ p1, p1 ≠ currentPath1 →
      actualPotential currentPath1 currentPath2 <
        actualPotential p1 currentPath2 := by
  intro p1 hp
  rcases path1_lists p1 with h | h | h | h | h | h
  all_goals try
    { unfold actualPotential
      rw [sum_arc, sum_arc]
      simp [actualLoad, currentPath1, currentPath2,
        DirectedPath.flow, arcListFlow, x, h]
      norm_num }
  exact (hp (DirectedPath.ext h)).elim

theorem every_actual_second_move_increases :
    ∀ p2, p2 ≠ currentPath2 →
      actualPotential currentPath1 currentPath2 <
        actualPotential currentPath1 p2 := by
  intro p2 hp
  rcases path2_lists p2 with h | h | h
  · exact (hp (DirectedPath.ext h)).elim
  all_goals
    unfold actualPotential
    rw [sum_arc, sum_arc]
    simp [actualLoad, currentPath1, currentPath2,
      DirectedPath.flow, arcListFlow, x, h]
    norm_num

def demand2 (_ : Commodity) : ℝ := 7

def commodityZ (i : Commodity) : Arc → ℤ :=
  match i with
  | ⟨0, _⟩ => fun
      | a0 | a2 | a8 => 108
      | a1 | a4 => 32
      | a5 => 25
      | a6 | a10 => 7
      | a11 => 133
      | _ => 0
  | ⟨1, _⟩ => fun
      | a1 | a4 | a6 | a9 => 140
      | _ => 0

theorem commodity_eq_scaled :
    ∀ i a, commodity i a =
      (1 / 20 : ℝ) * (commodityZ i a : ℝ) := by
  intro i a
  fin_cases i <;> fin_cases a <;>
    norm_num [commodity, commodityZ]

theorem commodityZ_divergence :
    ∀ i v,
      div tail head (commodityZ i) v =
        endpointBalance s (terminal i) 140 v := by
  decide

theorem commodity_is_flow :
    ∀ i, RealSTFlow tail head s (terminal i) 7 (commodity i) := by
  intro i
  constructor
  · exact commodity_nonnegative i
  · intro v
    have hfun : commodity i =
        fun a => (1 / 20 : ℝ) * (commodityZ i a : ℝ) :=
      funext (commodity_eq_scaled i)
    rw [hfun, div_const_mul, div_intCast, commodityZ_divergence]
    unfold endpointBalance realEndpointBalance
    split_ifs <;> norm_num

theorem x_is_fractional_multiflow :
    FractionalMultiflow tail head s terminal demand2 x := by
  have h := realSTFlow_sum tail head
    (terminal := terminal) (value := demand2) (flow := commodity)
    (fun i => by simpa [demand2] using commodity_is_flow i)
  have hx : x = fun a => ∑ i, commodity i a :=
    funext x_is_aggregate
  rw [hx]
  exact h

def StrictLocalMinimumAt
    (p1 : DirectedPath tail head s t1)
    (p2 : DirectedPath tail head s t2) : Prop :=
  (∀ q1, q1 ≠ p1 →
    actualPotential p1 p2 < actualPotential q1 p2) ∧
  (∀ q2, q2 ≠ p2 →
    actualPotential p1 p2 < actualPotential p1 q2)

def FinalGoodAt
    (p1 : DirectedPath tail head s t1)
    (p2 : DirectedPath tail head s t2) : Prop :=
  ∀ a, |actualLoad p1 p2 a - x a| ≤ 7

/-- **H04 full graph-level refutation.**  The quantified local-minimum
conditions range over every actual directed source-terminal path. -/
theorem full_graph_strict_local_minimum_refutation :
    IsRankedDAG tail head ∧
    FractionalMultiflow tail head s terminal demand2 x ∧
    ∃ p1 p2,
      StrictLocalMinimumAt p1 p2 ∧ ¬FinalGoodAt p1 p2 := by
  refine ⟨graph_is_acyclic, x_is_fractional_multiflow,
    currentPath1, currentPath2, ?_, ?_⟩
  · exact ⟨every_actual_first_move_increases,
      every_actual_second_move_increases⟩
  · intro h
    have ha := h a6
    have hp1 : currentPath1.flow a6 = 0 :=
      (currentPath1.flow_eq_zero_iff_not_mem a6).2 (by decide)
    have hp2 : currentPath2.flow a6 = 0 :=
      (currentPath2.flow_eq_zero_iff_not_mem a6).2 (by decide)
    have hload : actualLoad currentPath1 currentPath2 a6 = 0 := by
      simp [actualLoad, hp1, hp2]
    rw [hload] at ha
    norm_num [x] at ha

end H04

namespace H06

inductive Vertex
  | s | u | t1 | t2 | t3
  deriving DecidableEq, Fintype

inductive Arc
  | a | b1 | b2 | b3 | c1 | c2
  deriving DecidableEq, Fintype

open Vertex Arc

def tail : Arc → Vertex
  | a | c1 | c2 => s
  | b1 | b2 | b3 => u

def head : Arc → Vertex
  | a => u
  | b1 | c1 => t1
  | b2 | c2 => t2
  | b3 => t3

def rank : Vertex → Nat
  | s => 0
  | u => 1
  | t1 | t2 | t3 => 2

theorem graph_is_acyclic : IsRankedDAG tail head := by
  refine ⟨rank, ?_⟩
  intro z
  cases z <;> decide

def terminal : Commodity3 → Vertex
  | ⟨0, _⟩ => t1
  | ⟨1, _⟩ => t2
  | ⟨2, _⟩ => t3

def demandZ : Commodity3 → ℤ
  | ⟨0, _⟩ => 8
  | ⟨1, _⟩ => 5
  | ⟨2, _⟩ => 3

def demand (i : Commodity3) : ℝ := demandZ i

def graphInstance : K3Instance tail head where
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
  demand_order₁₂ := by norm_num [demand, demandZ]
  demand_order₂₃ := by norm_num [demand, demandZ]

def x1Z : Arc → ℤ
  | a | b1 | c1 => 4
  | _ => 0

def x2Z : Arc → ℤ
  | c2 => 5
  | _ => 0

def x3Z : Arc → ℤ
  | a | b3 => 3
  | _ => 0

def commodityZ : Commodity3 → Arc → ℤ
  | ⟨0, _⟩ => x1Z
  | ⟨1, _⟩ => x2Z
  | ⟨2, _⟩ => x3Z

def commodity (i : Commodity3) (z : Arc) : ℝ := commodityZ i z

theorem commodityZ_nonneg : ∀ i z, 0 ≤ commodityZ i z := by
  decide

theorem commodityZ_divergence :
    ∀ i v,
      div tail head (commodityZ i) v =
        endpointBalance s (terminal i) (demandZ i) v := by
  decide

theorem commodity_nonneg : ∀ i z, 0 ≤ commodity i z := by
  intro i z
  change (0 : ℝ) ≤ (commodityZ i z : ℝ)
  exact_mod_cast commodityZ_nonneg i z

theorem commodity_divergence :
    ∀ i v,
      div tail head (commodity i) v =
        realEndpointBalance s (terminal i) (demand i) v := by
  intro i v
  change
    div tail head (fun z => (commodityZ i z : ℝ)) v =
      realEndpointBalance s (terminal i) (demandZ i : ℝ) v
  rw [div_intCast, commodityZ_divergence]
  unfold endpointBalance realEndpointBalance
  push_cast
  rfl

def flow : K3FractionalFlow tail head graphInstance where
  commodity := commodity
  nonneg := commodity_nonneg
  divergence := commodity_divergence

def path1 : DirectedPath tail head s t1 where
  arcs := [a, b1]
  arcs_ne_nil := by simp
  arc_nodup := by decide
  start_eq := by rfl
  end_eq := by rfl
  chain := by simp [tail, head]
  vertex_nodup := by decide

def path2 : DirectedPath tail head s t2 where
  arcs := [a, b2]
  arcs_ne_nil := by simp
  arc_nodup := by decide
  start_eq := by rfl
  end_eq := by rfl
  chain := by simp [tail, head]
  vertex_nodup := by decide

def path3 : DirectedPath tail head s t3 where
  arcs := [a, b3]
  arcs_ne_nil := by simp
  arc_nodup := by decide
  start_eq := by rfl
  end_eq := by rfl
  chain := by simp [tail, head]
  vertex_nodup := by decide

def route : Routing tail head s terminal :=
  Fin.cases path1 (Fin.cases path2 (Fin.cases path3 (fun i => Fin.elim0 i)))

def roundedDemand : Commodity3 → ℝ
  | ⟨0, _⟩ => 6
  | ⟨1, _⟩ | ⟨2, _⟩ => 3

def roundedLoad (z : Arc) : ℝ :=
  routingLoad tail head roundedDemand route z

def selectedUpper (z : Arc) : ℝ :=
  max (if z ∈ path1.arcs then 6 else 0)
    (max (if z ∈ path2.arcs then 3 else 0)
      (if z ∈ path3.arcs then 3 else 0))

def C4Good : Prop :=
  ∀ z,
    (-6 : ℝ) ≤ roundedLoad z - flow.roundedAggregate z ∧
    roundedLoad z - flow.roundedAggregate z ≤ selectedUpper z

theorem route_is_c4_good : C4Good := by
  intro z
  fin_cases z <;>
    norm_num [C4Good, roundedLoad, roundedDemand, route,
      routingLoad, selectedUpper, path1, path2, path3,
      DirectedPath.flow, arcListFlow,
      K3FractionalFlow.roundedAggregate,
      K3FractionalFlow.normalized, flow, commodity,
      commodityZ, x1Z, x2Z, x3Z, graphInstance, demand, demandZ,
      K3Instance.e1, K3Instance.e2, K3Instance.m,
      K3Instance.q, K3Instance.d1, K3Instance.d2,
      K3Instance.d3, Fin.sum_univ_succ] <;>
    simp_all <;> norm_num

theorem route_is_not_final_good :
    ¬FinalGood tail head flow route := by
  intro h
  have ha := h a
  norm_num [FinalGood, routingLoad, route, path1, path2, path3,
    DirectedPath.flow, arcListFlow, K3FractionalFlow.aggregate,
    K3Instance.d1, graphInstance, demand, demandZ, flow, commodity,
    commodityZ, x1Z, x2Z, x3Z, Fin.sum_univ_succ,
    show a ≠ b1 by decide, show a ≠ b2 by decide,
    show a ≠ b3 by decide] at ha

/-- **H06 full graph-level refutation.** -/
theorem full_graph_l_c4_refutation :
    IsRankedDAG tail head ∧
    C4Good ∧
    ¬FinalGood tail head flow route :=
  ⟨graph_is_acyclic, route_is_c4_good, route_is_not_final_good⟩

end H06

namespace H07

inductive Vertex
  | s | u | t1 | t2 | t3
  deriving DecidableEq, Fintype

inductive Arc
  | laneA | laneB | c1 | c2 | c3
  deriving DecidableEq, Fintype

open Vertex Arc

def tail : Arc → Vertex
  | laneA | laneB => s
  | c1 | c2 | c3 => u

def head : Arc → Vertex
  | laneA | laneB => u
  | c1 => t1
  | c2 => t2
  | c3 => t3

def rank : Vertex → Nat
  | s => 0
  | u => 1
  | t1 | t2 | t3 => 2

theorem graph_is_acyclic : IsRankedDAG tail head := by
  refine ⟨rank, ?_⟩
  intro z
  cases z <;> decide

def terminal : Commodity3 → Vertex
  | ⟨0, _⟩ => t1
  | ⟨1, _⟩ => t2
  | ⟨2, _⟩ => t3

def demandZ : Commodity3 → ℤ
  | ⟨0, _⟩ => 8
  | ⟨1, _⟩ => 5
  | ⟨2, _⟩ => 4

def demand (i : Commodity3) : ℝ := demandZ i

def graphInstance : K3Instance tail head where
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
  demand_order₁₂ := by norm_num [demand, demandZ]
  demand_order₂₃ := by norm_num [demand, demandZ]

/-- Twice each fractional commodity flow, so all certificate data are
integer before the final factor `1/2`. -/
def x1Z : Arc → ℤ
  | laneA | laneB => 8
  | c1 => 16
  | _ => 0

def x2Z : Arc → ℤ
  | laneA | laneB => 5
  | c2 => 10
  | _ => 0

def x3Z : Arc → ℤ
  | laneA | laneB => 4
  | c3 => 8
  | _ => 0

def commodityZ : Commodity3 → Arc → ℤ
  | ⟨0, _⟩ => x1Z
  | ⟨1, _⟩ => x2Z
  | ⟨2, _⟩ => x3Z

def commodity (i : Commodity3) (z : Arc) : ℝ :=
  (1 / 2 : ℝ) * commodityZ i z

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
        endpointBalance s (terminal i) (2 * demandZ i) v := by
  decide

theorem commodity_divergence :
    ∀ i v,
      div tail head (commodity i) v =
        realEndpointBalance s (terminal i) (demand i) v := by
  intro i v
  rw [show commodity i =
      fun z => (1 / 2 : ℝ) * (commodityZ i z : ℝ) by rfl]
  rw [div_const_mul, div_intCast, commodityZ_divergence]
  unfold endpointBalance realEndpointBalance demand
  split_ifs <;> push_cast <;> ring

def flow : K3FractionalFlow tail head graphInstance where
  commodity := commodity
  nonneg := commodity_nonneg
  divergence := commodity_divergence

def pathA1 : DirectedPath tail head s t1 where
  arcs := [laneA, c1]
  arcs_ne_nil := by simp
  arc_nodup := by decide
  start_eq := by rfl
  end_eq := by rfl
  chain := by simp [tail, head]
  vertex_nodup := by decide

def pathA2 : DirectedPath tail head s t2 where
  arcs := [laneA, c2]
  arcs_ne_nil := by simp
  arc_nodup := by decide
  start_eq := by rfl
  end_eq := by rfl
  chain := by simp [tail, head]
  vertex_nodup := by decide

def pathA3 : DirectedPath tail head s t3 where
  arcs := [laneA, c3]
  arcs_ne_nil := by simp
  arc_nodup := by decide
  start_eq := by rfl
  end_eq := by rfl
  chain := by simp [tail, head]
  vertex_nodup := by decide

def pathB1 : DirectedPath tail head s t1 where
  arcs := [laneB, c1]
  arcs_ne_nil := by simp
  arc_nodup := by decide
  start_eq := by rfl
  end_eq := by rfl
  chain := by simp [tail, head]
  vertex_nodup := by decide

def pathB2 : DirectedPath tail head s t2 where
  arcs := [laneB, c2]
  arcs_ne_nil := by simp
  arc_nodup := by decide
  start_eq := by rfl
  end_eq := by rfl
  chain := by simp [tail, head]
  vertex_nodup := by decide

def pathB3 : DirectedPath tail head s t3 where
  arcs := [laneB, c3]
  arcs_ne_nil := by simp
  arc_nodup := by decide
  start_eq := by rfl
  end_eq := by rfl
  chain := by simp [tail, head]
  vertex_nodup := by decide

def routeA : Routing tail head s terminal :=
  Fin.cases pathA1
    (Fin.cases pathA2 (Fin.cases pathA3 (fun i => Fin.elim0 i)))

def routeB : Routing tail head s terminal :=
  Fin.cases pathB1
    (Fin.cases pathB2 (Fin.cases pathB3 (fun i => Fin.elim0 i)))

def roundedDemand : Commodity3 → ℝ
  | ⟨0, _⟩ => 8
  | ⟨1, _⟩ | ⟨2, _⟩ => 4

def roundedLoad
    (route : Routing tail head s terminal) (z : Arc) : ℝ :=
  routingLoad tail head roundedDemand route z

def selectedUpper
    (route : Routing tail head s terminal) (z : Arc) : ℝ :=
  max (if z ∈ (route 0).arcs then 8 else 0)
    (max (if z ∈ (route 1).arcs then 4 else 0)
      (if z ∈ (route 2).arcs then 4 else 0))

def C4Good (route : Routing tail head s terminal) : Prop :=
  ∀ z,
    (-8 : ℝ) ≤ roundedLoad route z - flow.roundedAggregate z ∧
    roundedLoad route z - flow.roundedAggregate z ≤
      selectedUpper route z

theorem routeA_is_c4_good : C4Good routeA := by
  intro z
  fin_cases z <;>
    norm_num [C4Good, roundedLoad, roundedDemand, routeA,
      routingLoad, selectedUpper, pathA1, pathA2, pathA3,
      DirectedPath.flow, arcListFlow,
      K3FractionalFlow.roundedAggregate,
      K3FractionalFlow.normalized, flow, commodity,
      commodityZ, x1Z, x2Z, x3Z, graphInstance, demand, demandZ,
      K3Instance.e1, K3Instance.e2, K3Instance.m,
      K3Instance.q, K3Instance.d1, K3Instance.d2,
      K3Instance.d3, Fin.sum_univ_succ] <;>
    simp_all <;> norm_num

theorem routeB_is_c4_good : C4Good routeB := by
  intro z
  fin_cases z <;>
    norm_num [C4Good, roundedLoad, roundedDemand, routeB,
      routingLoad, selectedUpper, pathB1, pathB2, pathB3,
      DirectedPath.flow, arcListFlow,
      K3FractionalFlow.roundedAggregate,
      K3FractionalFlow.normalized, flow, commodity,
      commodityZ, x1Z, x2Z, x3Z, graphInstance, demand, demandZ,
      K3Instance.e1, K3Instance.e2, K3Instance.m,
      K3Instance.q, K3Instance.d1, K3Instance.d2,
      K3Instance.d3, Fin.sum_univ_succ] <;>
    simp_all <;> norm_num

theorem rounded_barycenter :
    ∀ z,
      (1 / 2 : ℝ) * roundedLoad routeA z +
        (1 / 2 : ℝ) * roundedLoad routeB z =
      flow.roundedAggregate z := by
  intro z
  fin_cases z <;>
    norm_num [roundedLoad, roundedDemand, routeA, routeB,
      routingLoad, pathA1, pathA2, pathA3,
      pathB1, pathB2, pathB3,
      DirectedPath.flow, arcListFlow,
      K3FractionalFlow.roundedAggregate,
      K3FractionalFlow.normalized, flow, commodity,
      commodityZ, x1Z, x2Z, x3Z, graphInstance, demand, demandZ,
      K3Instance.e1, K3Instance.e2, K3Instance.m,
      K3Instance.q, K3Instance.d1, K3Instance.d2,
      K3Instance.d3, Fin.sum_univ_succ] <;>
    simp_all <;> norm_num

theorem routeA_is_damaged :
    ¬FinalGood tail head flow routeA := by
  intro h
  have ha := h laneA
  norm_num [FinalGood, routingLoad, routeA,
    pathA1, pathA2, pathA3, DirectedPath.flow, arcListFlow,
    K3FractionalFlow.aggregate, K3Instance.d1,
    graphInstance, demand, demandZ, flow, commodity,
    commodityZ, x1Z, x2Z, x3Z, Fin.sum_univ_succ,
    show laneA ≠ c1 by decide, show laneA ≠ c2 by decide,
    show laneA ≠ c3 by decide] at ha

theorem routeB_is_damaged :
    ¬FinalGood tail head flow routeB := by
  intro h
  have hb := h laneB
  norm_num [FinalGood, routingLoad, routeB,
    pathB1, pathB2, pathB3, DirectedPath.flow, arcListFlow,
    K3FractionalFlow.aggregate, K3Instance.d1,
    graphInstance, demand, demandZ, flow, commodity,
    commodityZ, x1Z, x2Z, x3Z, Fin.sum_univ_succ,
    show laneB ≠ c1 by decide, show laneB ≠ c2 by decide,
    show laneB ≠ c3 by decide] at hb

/-- **H07 full graph-level refutation.**  The weights are a probability
distribution, both actual routings are C4-good, their rounded barycenter
is the rounded fractional flow, and both are damaged. -/
theorem full_graph_a1_lt_one_refutation :
    IsRankedDAG tail head ∧
    (0 : ℝ) ≤ 1 / 2 ∧
    (1 / 2 : ℝ) + 1 / 2 = 1 ∧
    C4Good routeA ∧
    C4Good routeB ∧
    (∀ z,
      (1 / 2 : ℝ) * roundedLoad routeA z +
        (1 / 2 : ℝ) * roundedLoad routeB z =
      flow.roundedAggregate z) ∧
    ¬FinalGood tail head flow routeA ∧
    ¬FinalGood tail head flow routeB := by
  exact ⟨graph_is_acyclic, by norm_num, by norm_num,
    routeA_is_c4_good, routeB_is_c4_good, rounded_barycenter,
    routeA_is_damaged, routeB_is_damaged⟩

end H07

namespace H16

inductive Vertex
  | s | t1 | t2 | t3
  deriving DecidableEq, Fintype

inductive Arc
  | a | b | c | d
  deriving DecidableEq, Fintype

open Vertex Arc

def tail : Arc → Vertex
  | a | b | c => s
  | d => t2

def head : Arc → Vertex
  | a => t1
  | b => t2
  | c | d => t3

def rank : Vertex → Nat
  | s => 0
  | t1 | t2 => 1
  | t3 => 2

theorem graph_is_acyclic : IsRankedDAG tail head := by
  refine ⟨rank, ?_⟩
  intro z
  cases z <;> decide

def terminal : Commodity3 → Vertex
  | ⟨0, _⟩ => t1
  | ⟨1, _⟩ => t2
  | ⟨2, _⟩ => t3

def demandZ : Commodity3 → ℤ
  | ⟨0, _⟩ => 7
  | ⟨1, _⟩ => 5
  | ⟨2, _⟩ => 3

def demand (i : Commodity3) : ℝ := demandZ i

def graphInstance : K3Instance tail head where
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
  demand_order₁₂ := by norm_num [demand, demandZ]
  demand_order₂₃ := by norm_num [demand, demandZ]

/-- Twice the fractional commodity flows. -/
def x1Z : Arc → ℤ
  | a => 14
  | _ => 0

def x2Z : Arc → ℤ
  | b => 10
  | _ => 0

def x3Z : Arc → ℤ
  | b | c | d => 3
  | _ => 0

def commodityZ : Commodity3 → Arc → ℤ
  | ⟨0, _⟩ => x1Z
  | ⟨1, _⟩ => x2Z
  | ⟨2, _⟩ => x3Z

def commodity (i : Commodity3) (z : Arc) : ℝ :=
  (1 / 2 : ℝ) * commodityZ i z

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
        endpointBalance s (terminal i) (2 * demandZ i) v := by
  decide

theorem commodity_divergence :
    ∀ i v,
      div tail head (commodity i) v =
        realEndpointBalance s (terminal i) (demand i) v := by
  intro i v
  rw [show commodity i =
      fun z => (1 / 2 : ℝ) * (commodityZ i z : ℝ) by rfl]
  rw [div_const_mul, div_intCast, commodityZ_divergence]
  unfold endpointBalance realEndpointBalance demand
  split_ifs <;> push_cast <;> ring

def flow : K3FractionalFlow tail head graphInstance where
  commodity := commodity
  nonneg := commodity_nonneg
  divergence := commodity_divergence

/-- The actual two-commodity carrier required by S*: six units end at
`t1`, three at `t2`, and no carrier is absorbed at `t3`. -/
def Carrier (g : Arc → ℝ) : Prop :=
  (∀ z, 0 ≤ g z) ∧
  ∀ v,
    div tail head g v =
      realEndpointBalance s t1 6 v +
        realEndpointBalance s t2 3 v

theorem carrier_forces_exclusive_zero
    {g : Arc → ℝ} (hg : Carrier g) :
    g c = 0 ∧ g d = 0 := by
  rcases hg with ⟨hnonneg, hdiv⟩
  have ht3 := hdiv t3
  have hc := hnonneg c
  have hd := hnonneg d
  have hout :
      (Finset.univ.filter fun z : Arc => tail z = t3) = ∅ := by
    decide
  have hin :
      (Finset.univ.filter fun z : Arc => head z = t3) = {c, d} := by
    decide
  unfold div at ht3
  rw [hout, hin] at ht3
  simp [realEndpointBalance] at ht3
  constructor <;> linarith

def SStar
    (g : Arc → ℝ) (p3 : DirectedPath tail head s t3) : Prop :=
  Carrier g ∧
  ∀ z,
    flow.lowerWindow z - graphInstance.e2 ≤
      g z + graphInstance.e3 * (p3.flow z : ℝ) -
        flow.roundedAggregate z ∧
    g z + graphInstance.e3 * (p3.flow z : ℝ) -
        flow.roundedAggregate z ≤
      graphInstance.e2 - flow.upperWindow z

theorem third_path_uses_c_or_d
    (p3 : DirectedPath tail head s t3) :
    p3.flow c = 1 ∨ p3.flow d = 1 := by
  let last : Arc := p3.arcs.getLast p3.arcs_ne_nil
  have hhead : head last = t3 := by
    exact p3.end_eq
  have hlast : last = c ∨ last = d := by
    dsimp [last] at hhead ⊢
    generalize p3.arcs.getLast p3.arcs_ne_nil = z at hhead
    cases z <;> simp [head] at hhead ⊢
  have hmem : last ∈ p3.arcs :=
    List.getLast_mem p3.arcs_ne_nil
  rcases hlast with hc | hd
  · rw [hc] at hmem
    exact Or.inl ((p3.flow_eq_one_iff_mem c).2 hmem)
  · rw [hd] at hmem
    exact Or.inr ((p3.flow_eq_one_iff_mem d).2 hmem)

theorem exact_exclusive_windows :
    flow.roundedAggregate c = 3 / 2 ∧
    flow.roundedAggregate d = 3 / 2 ∧
    flow.upperWindow c = 2 ∧
    flow.upperWindow d = 2 := by
  norm_num [K3FractionalFlow.roundedAggregate,
    K3FractionalFlow.normalized, K3FractionalFlow.upperWindow,
    flow, commodity, commodityZ, x1Z, x2Z, x3Z,
    graphInstance, demand, demandZ,
    K3Instance.e1, K3Instance.e2, K3Instance.e3,
    K3Instance.m, K3Instance.q, K3Instance.d1,
    K3Instance.d2, K3Instance.d3,
    K3Instance.rho1, K3Instance.rho2]

/-- **H16 full graph-level refutation.** -/
theorem full_graph_sstar_refutation :
    IsRankedDAG tail head ∧
    ¬∃ (g : Arc → ℝ) (p3 : DirectedPath tail head s t3),
      SStar g p3 := by
  refine ⟨graph_is_acyclic, ?_⟩
  rintro ⟨g, p3, hg⟩
  have hzero := carrier_forces_exclusive_zero hg.1
  have hwindows := exact_exclusive_windows
  rcases third_path_uses_c_or_d p3 with hc | hd
  · have hu := (hg.2 c).2
    rw [hzero.1, hc, hwindows.1, hwindows.2.2.1] at hu
    norm_num [graphInstance, demand, demandZ,
      K3Instance.e2, K3Instance.e3, K3Instance.m,
      K3Instance.d2, K3Instance.d3] at hu
  · have hu := (hg.2 d).2
    rw [hzero.2, hd, hwindows.2.1, hwindows.2.2.2] at hu
    norm_num [graphInstance, demand, demandZ,
      K3Instance.e2, K3Instance.e3, K3Instance.m,
      K3Instance.d2, K3Instance.d3] at hu

end H16

end

end Msverify.K3.Historical.GraphCertificates

/-
# CostCounterexample.lean — Stage 2 / B14--B16

An exact encoding of the seven-vertex, nine-arc appendix instance.  The
route classification proves that the displayed two paths are all directed
source-terminal paths; the final certificates therefore quantify over all
eight unsplittable routings, not merely a hand-picked route list.
-/
import Msverify.EstablishedBounds.General

namespace Msverify.EstablishedBounds.CostInstance

inductive Vertex
  | s | u | v | w | t1 | t2 | t3
  deriving DecidableEq, Fintype

inductive Arc
  | st1 | st2 | su | uv | ut3 | vt1 | vw | wt2 | wt3
  deriving DecidableEq, Fintype

inductive Commodity
  | c1 | c2 | c3
  deriving DecidableEq, Fintype

open Vertex Arc Commodity

def tail : Arc → Vertex
  | st1 | st2 | su => s
  | uv | ut3 => u
  | vt1 | vw => v
  | wt2 | wt3 => w

def head : Arc → Vertex
  | st1 | vt1 => t1
  | st2 | wt2 => t2
  | ut3 | wt3 => t3
  | su => u
  | uv => v
  | vw => w

def terminal : Commodity → Vertex
  | c1 => t1
  | c2 => t2
  | c3 => t3

def demand : Commodity → ℤ
  | c1 => 15
  | c2 => 10
  | c3 => 15

def arcCost : Arc → ℤ
  | st1 => 2
  | st2 => 3
  | ut3 => 2
  | _ => 0

def fractionalLoad : Arc → ℤ
  | st1 => 10
  | st2 => 6
  | su => 24
  | uv => 14
  | ut3 => 10
  | vt1 => 5
  | vw => 9
  | wt2 => 4
  | wt3 => 5

theorem graph_is_acyclic : IsRankedDAG tail head := by
  refine ⟨fun
    | s => 0
    | u => 1
    | v => 2
    | w => 3
    | t1 | t2 | t3 => 4, ?_⟩
  intro a
  cases a <;> decide

def paid1 : DirectedPath tail head s t1 where
  arcs := [st1]
  arcs_ne_nil := by decide
  arc_nodup := by decide
  start_eq := by decide
  end_eq := by decide
  chain := by decide
  vertex_nodup := by decide

def free1 : DirectedPath tail head s t1 where
  arcs := [su, uv, vt1]
  arcs_ne_nil := by decide
  arc_nodup := by decide
  start_eq := by decide
  end_eq := by decide
  chain := by decide
  vertex_nodup := by decide

def paid2 : DirectedPath tail head s t2 where
  arcs := [st2]
  arcs_ne_nil := by decide
  arc_nodup := by decide
  start_eq := by decide
  end_eq := by decide
  chain := by decide
  vertex_nodup := by decide

def free2 : DirectedPath tail head s t2 where
  arcs := [su, uv, vw, wt2]
  arcs_ne_nil := by decide
  arc_nodup := by decide
  start_eq := by decide
  end_eq := by decide
  chain := by decide
  vertex_nodup := by decide

def paid3 : DirectedPath tail head s t3 where
  arcs := [su, ut3]
  arcs_ne_nil := by decide
  arc_nodup := by decide
  start_eq := by decide
  end_eq := by decide
  chain := by decide
  vertex_nodup := by decide

def free3 : DirectedPath tail head s t3 where
  arcs := [su, uv, vw, wt3]
  arcs_ne_nil := by decide
  arc_nodup := by decide
  start_eq := by decide
  end_eq := by decide
  chain := by decide
  vertex_nodup := by decide

/-- `true` selects the cost-30 path; `false` selects the free path. -/
def path : (i : Commodity) → Bool →
    DirectedPath tail head s (terminal i)
  | c1, true => paid1
  | c1, false => free1
  | c2, true => paid2
  | c2, false => free2
  | c3, true => paid3
  | c3, false => free3

/-- Real demand vector for the fractional-flow interface. -/
def realDemand (i : Commodity) : ℝ := demand i

/-- Amount of each commodity sent on its cost-30 path. -/
def paidAmount : Commodity → ℝ
  | c1 => 10
  | c2 => 6
  | c3 => 10

/-- The remaining amount is sent on the corresponding zero-cost path. -/
def freeAmount (i : Commodity) : ℝ :=
  realDemand i - paidAmount i

/-- The actual commodity decomposition underlying the displayed aggregate
fractional load. -/
def fractionalCommodity (i : Commodity) (a : Arc) : ℝ :=
  paidAmount i * ((path i true).flow a : ℝ) +
    freeAmount i * ((path i false).flow a : ℝ)

theorem paidAmount_nonneg (i : Commodity) : 0 ≤ paidAmount i := by
  cases i <;> norm_num [paidAmount]

theorem freeAmount_nonneg (i : Commodity) : 0 ≤ freeAmount i := by
  cases i <;> norm_num [freeAmount, realDemand, demand, paidAmount]

theorem paid_add_free (i : Commodity) :
    paidAmount i + freeAmount i = realDemand i := by
  simp [freeAmount]

/-- Each displayed commodity vector is a genuine source--terminal flow of
the stated value, not merely an arc-vector chosen to fit the cost table. -/
theorem fractionalCommodity_is_flow (i : Commodity) :
    RealSTFlow tail head s (terminal i) (realDemand i)
      (fractionalCommodity i) := by
  constructor
  · intro a
    exact add_nonneg
      (mul_nonneg (paidAmount_nonneg i)
        (by exact_mod_cast (path i true).flow_nonneg a))
      (mul_nonneg (freeAmount_nonneg i)
        (by exact_mod_cast (path i false).flow_nonneg a))
  · intro v
    calc
      div tail head (fractionalCommodity i) v =
          div tail head
              (fun a => paidAmount i * ((path i true).flow a : ℝ)) v +
            div tail head
              (fun a => freeAmount i * ((path i false).flow a : ℝ)) v := by
                unfold fractionalCommodity div
                rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
                ring
      _ =
          realEndpointBalance s (terminal i) (paidAmount i) v +
            realEndpointBalance s (terminal i) (freeAmount i) v := by
              rw [(path i true).real_div_smul,
                (path i false).real_div_smul]
      _ = realEndpointBalance s (terminal i) (realDemand i) v := by
            unfold realEndpointBalance
            rw [← paid_add_free i]
            split_ifs <;> ring

/-- The three commodity flows sum exactly to the displayed load vector. -/
theorem fractionalCommodity_sum (a : Arc) :
    ∑ i, fractionalCommodity i a = (fractionalLoad a : ℝ) := by
  rw [show (Finset.univ : Finset Commodity) = {c1, c2, c3} by decide]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  fin_cases a <;>
    simp [fractionalCommodity, paidAmount, freeAmount, realDemand,
      demand, fractionalLoad, path, paid1, free1, paid2, free2, paid3,
      free3, DirectedPath.flow, arcListFlow] <;> norm_num

/-- The vector used in B14--B16 is a feasible fractional multiflow for the
displayed demands. -/
theorem fractionalLoad_is_fractional :
    FractionalMultiflow tail head s terminal realDemand
      (fun a => (fractionalLoad a : ℝ)) := by
  have h :=
    realSTFlow_sum tail head
      (flow := fractionalCommodity)
      (value := realDemand)
      fractionalCommodity_is_flow
  simpa only [fractionalCommodity_sum] using h

theorem arcCost_nonneg (a : Arc) : 0 ≤ arcCost a := by
  cases a <;> decide

theorem realDemand_positive (i : Commodity) : 0 < realDemand i := by
  cases i <;> norm_num [realDemand, demand]

theorem realDemand_le_fifteen (i : Commodity) :
    realDemand i ≤ 15 := by
  cases i <;> norm_num [realDemand, demand]

theorem realDemand_attains_fifteen :
    ∃ i, realDemand i = 15 :=
  ⟨c1, by norm_num [realDemand, demand]⟩

/-- All structural hypotheses of the cost conjectures hold on the displayed
instance. -/
theorem valid_fractional_cost_instance :
    IsRankedDAG tail head ∧
    FractionalMultiflow tail head s terminal realDemand
      (fun a => (fractionalLoad a : ℝ)) ∧
    (∀ a, 0 ≤ arcCost a) ∧
    (∀ i, 0 < realDemand i) ∧
    (∀ i, realDemand i ≤ 15) ∧
    (∃ i, realDemand i = 15) :=
  ⟨graph_is_acyclic, fractionalLoad_is_fractional, arcCost_nonneg,
    realDemand_positive, realDemand_le_fifteen,
    realDemand_attains_fifteen⟩

/-- Elementary arc-walk predicate used only to prove path exhaustion. -/
def ArcWalk (start finish : Vertex) : List Arc → Prop
  | [] => start = finish
  | a :: rest => tail a = start ∧ ArcWalk (head a) finish rest

theorem arcWalk_cons_tail
    {start finish : Vertex} {a : Arc} {rest : List Arc}
    (h : ArcWalk start finish (a :: rest)) :
    tail a = start := h.1

theorem arcWalk_cons_rest
    {start finish : Vertex} {a : Arc} {rest : List Arc}
    (h : ArcWalk start finish (a :: rest)) :
    ArcWalk (head a) finish rest := h.2

theorem arcWalk_from_sink
    (sink finish : Vertex) (arcs : List Arc)
    (hsink : ∀ a, tail a ≠ sink)
    (hwalk : ArcWalk sink finish arcs) :
    arcs = [] ∧ sink = finish := by
  cases arcs with
  | nil => simpa [ArcWalk] using hwalk
  | cons a rest =>
      have htail : tail a = sink := arcWalk_cons_tail hwalk
      exact (hsink a htail).elim

theorem path_to_arcWalk {start finish : Vertex}
    (p : DirectedPath tail head start finish) :
    ArcWalk start finish p.arcs := by
  have aux :
      ∀ (arcs : List Arc) (hne : arcs ≠ []),
        arcs.IsChain (fun a b => head a = tail b) →
        ArcWalk
          (tail (arcs.head hne))
          (head (arcs.getLast hne)) arcs := by
    intro arcs
    induction arcs using List.twoStepInduction with
    | nil =>
        intro hne
        exact (hne rfl).elim
    | singleton a =>
        intro _ _
        simp [ArcWalk]
    | cons_cons a b rest _ ih =>
        intro _ hchain
        change
          tail a = tail a ∧
            ArcWalk (head a) (head ((a :: b :: rest).getLast (by simp)))
              (b :: rest)
        refine ⟨rfl, ?_⟩
        rw [hchain.rel]
        simpa using ih b (by simp) hchain.tail
  simpa [p.start_eq, p.end_eq] using
    aux p.arcs p.arcs_ne_nil p.chain

theorem tail_s_cases (a : Arc) (h : tail a = s) :
    a = st1 ∨ a = st2 ∨ a = su := by
  cases a <;> simp_all [tail]

theorem tail_u_cases (a : Arc) (h : tail a = u) :
    a = uv ∨ a = ut3 := by
  cases a <;> simp_all [tail]

theorem tail_v_cases (a : Arc) (h : tail a = v) :
    a = vt1 ∨ a = vw := by
  cases a <;> simp_all [tail]

theorem tail_w_cases (a : Arc) (h : tail a = w) :
    a = wt2 ∨ a = wt3 := by
  cases a <;> simp_all [tail]

theorem terminal_is_sink (z : Vertex)
    (hz : z = t1 ∨ z = t2 ∨ z = t3) :
    ∀ a, tail a ≠ z := by
  rcases hz with rfl | rfl | rfl <;>
    intro a <;> cases a <;> decide

theorem no_walk_w_t1 (arcs : List Arc) :
    ¬ ArcWalk w t1 arcs := by
  intro h
  cases arcs with
  | nil => simp [ArcWalk] at h
  | cons a rest =>
      have hw : tail a = w := arcWalk_cons_tail h
      have hr : ArcWalk (head a) t1 rest := arcWalk_cons_rest h
      rcases tail_w_cases a hw with rfl | rfl
      · have hs := arcWalk_from_sink t2 t1 rest
          (terminal_is_sink t2 (Or.inr (Or.inl rfl))) hr
        simp at hs
      · have hs := arcWalk_from_sink t3 t1 rest
          (terminal_is_sink t3 (Or.inr (Or.inr rfl))) hr
        simp at hs

theorem walk_w_t2 (arcs : List Arc)
    (h : ArcWalk w t2 arcs) : arcs = [wt2] := by
  cases arcs with
  | nil => simp [ArcWalk] at h
  | cons a rest =>
      have hw : tail a = w := arcWalk_cons_tail h
      have hr : ArcWalk (head a) t2 rest := arcWalk_cons_rest h
      rcases tail_w_cases a hw with rfl | rfl
      · have hs := arcWalk_from_sink t2 t2 rest
          (terminal_is_sink t2 (Or.inr (Or.inl rfl))) hr
        simp [hs.1]
      · have hs := arcWalk_from_sink t3 t2 rest
          (terminal_is_sink t3 (Or.inr (Or.inr rfl))) hr
        simp at hs

theorem walk_w_t3 (arcs : List Arc)
    (h : ArcWalk w t3 arcs) : arcs = [wt3] := by
  cases arcs with
  | nil => simp [ArcWalk] at h
  | cons a rest =>
      have hw : tail a = w := arcWalk_cons_tail h
      have hr : ArcWalk (head a) t3 rest := arcWalk_cons_rest h
      rcases tail_w_cases a hw with rfl | rfl
      · have hs := arcWalk_from_sink t2 t3 rest
          (terminal_is_sink t2 (Or.inr (Or.inl rfl))) hr
        simp at hs
      · have hs := arcWalk_from_sink t3 t3 rest
          (terminal_is_sink t3 (Or.inr (Or.inr rfl))) hr
        simp [hs.1]

theorem walk_v_t1 (arcs : List Arc)
    (h : ArcWalk v t1 arcs) : arcs = [vt1] := by
  cases arcs with
  | nil => simp [ArcWalk] at h
  | cons a rest =>
      have hv : tail a = v := arcWalk_cons_tail h
      have hr : ArcWalk (head a) t1 rest := arcWalk_cons_rest h
      rcases tail_v_cases a hv with rfl | rfl
      · have hs := arcWalk_from_sink t1 t1 rest
          (terminal_is_sink t1 (Or.inl rfl)) hr
        simp [hs.1]
      · exact (no_walk_w_t1 rest hr).elim

theorem walk_v_t2 (arcs : List Arc)
    (h : ArcWalk v t2 arcs) : arcs = [vw, wt2] := by
  cases arcs with
  | nil => simp [ArcWalk] at h
  | cons a rest =>
      have hv : tail a = v := arcWalk_cons_tail h
      have hr : ArcWalk (head a) t2 rest := arcWalk_cons_rest h
      rcases tail_v_cases a hv with rfl | rfl
      · have hs := arcWalk_from_sink t1 t2 rest
          (terminal_is_sink t1 (Or.inl rfl)) hr
        simp at hs
      · rw [walk_w_t2 rest hr]

theorem walk_v_t3 (arcs : List Arc)
    (h : ArcWalk v t3 arcs) : arcs = [vw, wt3] := by
  cases arcs with
  | nil => simp [ArcWalk] at h
  | cons a rest =>
      have hv : tail a = v := arcWalk_cons_tail h
      have hr : ArcWalk (head a) t3 rest := arcWalk_cons_rest h
      rcases tail_v_cases a hv with rfl | rfl
      · have hs := arcWalk_from_sink t1 t3 rest
          (terminal_is_sink t1 (Or.inl rfl)) hr
        simp at hs
      · rw [walk_w_t3 rest hr]

theorem walk_u_t1 (arcs : List Arc)
    (h : ArcWalk u t1 arcs) : arcs = [uv, vt1] := by
  cases arcs with
  | nil => simp [ArcWalk] at h
  | cons a rest =>
      have hu : tail a = u := arcWalk_cons_tail h
      have hr : ArcWalk (head a) t1 rest := arcWalk_cons_rest h
      rcases tail_u_cases a hu with rfl | rfl
      · rw [walk_v_t1 rest hr]
      · have hs := arcWalk_from_sink t3 t1 rest
          (terminal_is_sink t3 (Or.inr (Or.inr rfl))) hr
        simp at hs

theorem walk_u_t2 (arcs : List Arc)
    (h : ArcWalk u t2 arcs) : arcs = [uv, vw, wt2] := by
  cases arcs with
  | nil => simp [ArcWalk] at h
  | cons a rest =>
      have hu : tail a = u := arcWalk_cons_tail h
      have hr : ArcWalk (head a) t2 rest := arcWalk_cons_rest h
      rcases tail_u_cases a hu with rfl | rfl
      · rw [walk_v_t2 rest hr]
      · have hs := arcWalk_from_sink t3 t2 rest
          (terminal_is_sink t3 (Or.inr (Or.inr rfl))) hr
        simp at hs

theorem walk_u_t3 (arcs : List Arc)
    (h : ArcWalk u t3 arcs) :
    arcs = [ut3] ∨ arcs = [uv, vw, wt3] := by
  cases arcs with
  | nil => simp [ArcWalk] at h
  | cons a rest =>
      have hu : tail a = u := arcWalk_cons_tail h
      have hr : ArcWalk (head a) t3 rest := arcWalk_cons_rest h
      rcases tail_u_cases a hu with rfl | rfl
      · right
        rw [walk_v_t3 rest hr]
      · left
        have hs := arcWalk_from_sink t3 t3 rest
          (terminal_is_sink t3 (Or.inr (Or.inr rfl))) hr
        simp [hs.1]

theorem walk_s_t1 (arcs : List Arc)
    (h : ArcWalk s t1 arcs) :
    arcs = [st1] ∨ arcs = [su, uv, vt1] := by
  cases arcs with
  | nil => simp [ArcWalk] at h
  | cons a rest =>
      have hs : tail a = s := arcWalk_cons_tail h
      have hr : ArcWalk (head a) t1 rest := arcWalk_cons_rest h
      rcases tail_s_cases a hs with rfl | rfl | rfl
      · left
        have hz := arcWalk_from_sink t1 t1 rest
          (terminal_is_sink t1 (Or.inl rfl)) hr
        simp [hz.1]
      · have hz := arcWalk_from_sink t2 t1 rest
          (terminal_is_sink t2 (Or.inr (Or.inl rfl))) hr
        simp at hz
      · right
        rw [walk_u_t1 rest hr]

theorem walk_s_t2 (arcs : List Arc)
    (h : ArcWalk s t2 arcs) :
    arcs = [st2] ∨ arcs = [su, uv, vw, wt2] := by
  cases arcs with
  | nil => simp [ArcWalk] at h
  | cons a rest =>
      have hs : tail a = s := arcWalk_cons_tail h
      have hr : ArcWalk (head a) t2 rest := arcWalk_cons_rest h
      rcases tail_s_cases a hs with rfl | rfl | rfl
      · have hz := arcWalk_from_sink t1 t2 rest
          (terminal_is_sink t1 (Or.inl rfl)) hr
        simp at hz
      · left
        have hz := arcWalk_from_sink t2 t2 rest
          (terminal_is_sink t2 (Or.inr (Or.inl rfl))) hr
        simp [hz.1]
      · right
        rw [walk_u_t2 rest hr]

theorem walk_s_t3 (arcs : List Arc)
    (h : ArcWalk s t3 arcs) :
    arcs = [su, ut3] ∨ arcs = [su, uv, vw, wt3] := by
  cases arcs with
  | nil => simp [ArcWalk] at h
  | cons a rest =>
      have hs : tail a = s := arcWalk_cons_tail h
      have hr : ArcWalk (head a) t3 rest := arcWalk_cons_rest h
      rcases tail_s_cases a hs with rfl | rfl | rfl
      · have hz := arcWalk_from_sink t1 t3 rest
          (terminal_is_sink t1 (Or.inl rfl)) hr
        simp at hz
      · have hz := arcWalk_from_sink t2 t3 rest
          (terminal_is_sink t2 (Or.inr (Or.inl rfl))) hr
        simp at hz
      · simpa using walk_u_t3 rest hr

/-- Every actual graph path is one of the two displayed paths. -/
theorem path_complete (i : Commodity)
    (p : DirectedPath tail head s (terminal i)) :
    ∃ paid : Bool, p = path i paid := by
  have hw := path_to_arcWalk p
  cases i with
  | c1 =>
      rcases walk_s_t1 p.arcs hw with h | h
      · exact ⟨true, DirectedPath.ext h⟩
      · exact ⟨false, DirectedPath.ext h⟩
  | c2 =>
      rcases walk_s_t2 p.arcs hw with h | h
      · exact ⟨true, DirectedPath.ext h⟩
      · exact ⟨false, DirectedPath.ext h⟩
  | c3 =>
      rcases walk_s_t3 p.arcs hw with h | h
      · exact ⟨true, DirectedPath.ext h⟩
      · exact ⟨false, DirectedPath.ext h⟩

abbrev Choice := Commodity → Bool

def encodedRouting (choice : Choice) :
    Routing tail head s terminal :=
  fun i => path i (choice i)

def encodedLoad (choice : Choice) : Arc → ℤ :=
  intRoutingLoad tail head demand (encodedRouting choice)

def encodedCost (choice : Choice) : ℤ :=
  ∑ a, arcCost a * encodedLoad choice a

def fractionalCost : ℤ :=
  ∑ a, arcCost a * fractionalLoad a

def UpperGood (choice : Choice) : Prop :=
  ∀ a, encodedLoad choice a ≤ fractionalLoad a + 15

def TwoSidedGood (choice : Choice) : Prop :=
  ∀ a, |encodedLoad choice a - fractionalLoad a| ≤ 15

/-- Exact finite convex-combination formulation used by
Morell--Skutella Conjecture 2 on this instance.  Coefficients outside the
two-sided-good set must be zero, and the weighted load must reproduce the
displayed fractional load on every arc. -/
def TwoSidedConvexRepresentation (coeff : Choice → ℝ) : Prop :=
  (∀ choice, 0 ≤ coeff choice) ∧
  (∑ choice, coeff choice = 1) ∧
  (∀ choice, coeff choice ≠ 0 → TwoSidedGood choice) ∧
  ∀ a,
    ∑ choice, coeff choice * (encodedLoad choice a : ℝ) =
      (fractionalLoad a : ℝ)

/-- Real-valued cost of an encoded routing. -/
def realEncodedCost (choice : Choice) : ℝ :=
  ∑ a, (arcCost a : ℝ) * (encodedLoad choice a : ℝ)

/-- Real-valued cost of the displayed fractional load. -/
def realFractionalCost : ℝ :=
  ∑ a, (arcCost a : ℝ) * (fractionalLoad a : ℝ)

instance (choice : Choice) : Decidable (UpperGood choice) :=
  Fintype.decidableForallFintype

instance (choice : Choice) : Decidable (TwoSidedGood choice) :=
  Fintype.decidableForallFintype

theorem fractional_cost_exact : fractionalCost = 58 := by
  decide

theorem realEncodedCost_eq_cast (choice : Choice) :
    realEncodedCost choice = (encodedCost choice : ℝ) := by
  simp [realEncodedCost, encodedCost]

theorem realFractionalCost_eq_cast :
    realFractionalCost = (fractionalCost : ℝ) := by
  simp [realFractionalCost, fractionalCost]

theorem real_fractional_cost_exact : realFractionalCost = 58 := by
  rw [realFractionalCost_eq_cast, fractional_cost_exact]
  norm_num

/-- Exact enumeration of all eight routings: every upper-good routing costs
at least 60. -/
theorem all_upper_good_cost_at_least_sixty :
    ∀ choice : Choice, UpperGood choice → 60 ≤ encodedCost choice := by
  letI : DecidablePred UpperGood :=
    fun _ => Fintype.decidableForallFintype
  letI : DecidablePred
      (fun choice : Choice =>
        UpperGood choice → 60 ≤ encodedCost choice) :=
    fun _ => inferInstance
  letI : Decidable
      (∀ choice : Choice, UpperGood choice →
        60 ≤ encodedCost choice) :=
    Fintype.decidableForallFintype
  decide

theorem sixty_is_attained :
    let choice : Choice := fun
      | c1 => true
      | c2 => true
      | c3 => false
    UpperGood choice ∧ encodedCost choice = 60 := by
  letI : Decidable (UpperGood (fun
      | c1 => true
      | c2 => true
      | c3 => false)) :=
    Fintype.decidableForallFintype
  decide

/-- B14: the exact Goemans cost assertion fails on this graph. -/
theorem goemans_cost_conjecture_false :
    fractionalCost = 58 ∧
    (∀ choice : Choice, UpperGood choice →
      fractionalCost < encodedCost choice) ∧
    (∃ choice : Choice, UpperGood choice ∧ encodedCost choice = 60) := by
  refine ⟨fractional_cost_exact, ?_, ?_⟩
  · intro choice hgood
    have h60 := all_upper_good_cost_at_least_sixty choice hgood
    rw [fractional_cost_exact]
    omega
  · exact ⟨fun
      | c1 => true
      | c2 => true
      | c3 => false, sixty_is_attained⟩

/-- The route-option enumeration is exhaustive for actual graph routings. -/
theorem every_routing_encoded
    (route : Routing tail head s terminal) :
    ∃ choice : Choice, route = encodedRouting choice := by
  classical
  choose choice hchoice using fun i => path_complete i (route i)
  exact ⟨choice, funext hchoice⟩

/-- Graph-level B14, quantified over every actual source-terminal routing. -/
theorem every_upper_good_graph_routing_cost_ge_sixty
    (route : Routing tail head s terminal)
    (hgood : ∀ a,
      intRoutingLoad tail head demand route a ≤ fractionalLoad a + 15) :
    60 ≤ ∑ a, arcCost a * intRoutingLoad tail head demand route a := by
  obtain ⟨choice, rfl⟩ := every_routing_encoded route
  exact all_upper_good_cost_at_least_sixty choice hgood

/-- Exact graph-quantified negation of Goemans' cost conclusion. -/
theorem no_upper_good_graph_routing_at_fractional_cost :
    ¬ ∃ route : Routing tail head s terminal,
      (∀ a,
        intRoutingLoad tail head demand route a ≤
          fractionalLoad a + 15) ∧
      (∑ a,
        arcCost a * intRoutingLoad tail head demand route a) ≤
          fractionalCost := by
  rintro ⟨route, hupper, hcost⟩
  have h60 :=
    every_upper_good_graph_routing_cost_ge_sixty route hupper
  rw [fractional_cost_exact] at hcost
  omega

/-- B15's direct finite implication: the stronger cost-plus-two-sided
claim is false because two-sided feasibility implies upper feasibility. -/
theorem conjectureTwo_false_on_instance :
    ¬ ∃ choice : Choice,
      TwoSidedGood choice ∧ encodedCost choice ≤ fractionalCost := by
  rintro ⟨choice, htwo, hcost⟩
  have hupper : UpperGood choice := by
    intro a
    have ha := abs_le.mp (htwo a)
    omega
  have h60 := all_upper_good_cost_at_least_sixty choice hupper
  rw [fractional_cost_exact] at hcost
  omega

/-- Linearity of cost: any coefficients reproducing the fractional load
also reproduce its cost. -/
theorem weighted_real_cost_eq
    (coeff : Choice → ℝ)
    (hload : ∀ a,
      ∑ choice, coeff choice * (encodedLoad choice a : ℝ) =
        (fractionalLoad a : ℝ)) :
    ∑ choice, coeff choice * realEncodedCost choice =
      realFractionalCost := by
  unfold realEncodedCost realFractionalCost
  calc
    (∑ choice, coeff choice *
        ∑ a, (arcCost a : ℝ) * (encodedLoad choice a : ℝ)) =
      ∑ choice, ∑ a,
        coeff choice *
          ((arcCost a : ℝ) * (encodedLoad choice a : ℝ)) := by
        apply Finset.sum_congr rfl
        intro choice _
        rw [Finset.mul_sum]
    _ = ∑ a, ∑ choice,
        coeff choice *
          ((arcCost a : ℝ) * (encodedLoad choice a : ℝ)) := by
        rw [Finset.sum_comm]
    _ = ∑ a, (arcCost a : ℝ) *
        ∑ choice, coeff choice * (encodedLoad choice a : ℝ) := by
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro choice _
      ring
    _ = ∑ a, (arcCost a : ℝ) * (fractionalLoad a : ℝ) := by
      apply Finset.sum_congr rfl
      intro a _
      rw [hload a]

/-- B15 in its literal convex-hull form: the fractional load is not a
convex combination of the two-sided-good unsplittable loads. -/
theorem conjectureTwo_convex_hull_false :
    ¬ ∃ coeff : Choice → ℝ,
      TwoSidedConvexRepresentation coeff := by
  rintro ⟨coeff, hnonneg, hsum, hsupport, hload⟩
  have hterm :
      ∀ choice : Choice,
        60 * coeff choice ≤ coeff choice * realEncodedCost choice := by
    intro choice
    by_cases hzero : coeff choice = 0
    · simp [hzero]
    · have hgood := hsupport choice hzero
      have hupper : UpperGood choice := by
        intro a
        have ha := abs_le.mp (hgood a)
        omega
      have hcostInt :=
        all_upper_good_cost_at_least_sixty choice hupper
      have hcostReal : (60 : ℝ) ≤ realEncodedCost choice := by
        rw [realEncodedCost_eq_cast]
        exact_mod_cast hcostInt
      simpa [mul_comm] using
        mul_le_mul_of_nonneg_left hcostReal (hnonneg choice)
  have hsumcost :
      ∑ choice, 60 * coeff choice ≤
        ∑ choice, coeff choice * realEncodedCost choice :=
    Finset.sum_le_sum fun choice _ => hterm choice
  have hleft :
      ∑ choice, 60 * coeff choice = (60 : ℝ) := by
    rw [← Finset.mul_sum, hsum]
    norm_num
  have hright :=
    weighted_real_cost_eq coeff hload
  rw [hleft, hright, real_fractional_cost_exact] at hsumcost
  norm_num at hsumcost

/-- B15 in actual graph-routing form, rather than only the eight-choice
encoding. -/
theorem no_two_sided_good_graph_routing_at_fractional_cost :
    ¬ ∃ route : Routing tail head s terminal,
      (∀ a,
        |intRoutingLoad tail head demand route a -
          fractionalLoad a| ≤ 15) ∧
      (∑ a,
        arcCost a * intRoutingLoad tail head demand route a) ≤
          fractionalCost := by
  rintro ⟨route, htwo, hcost⟩
  obtain ⟨choice, rfl⟩ := every_routing_encoded route
  exact conjectureTwo_false_on_instance ⟨choice, htwo, hcost⟩

/-- Two-sided-goodness for an arbitrary actual graph routing. -/
def GraphTwoSidedGood
    (route : Routing tail head s terminal) : Prop :=
  ∀ a,
    |intRoutingLoad tail head demand route a - fractionalLoad a| ≤ 15

/-- Real cost of an arbitrary actual graph routing. -/
def graphRoutingRealCost
    (route : Routing tail head s terminal) : ℝ :=
  ∑ a, (arcCost a : ℝ) *
    (intRoutingLoad tail head demand route a : ℝ)

/-- Literal graph-routing convex representation from Conjecture 2. -/
def GraphTwoSidedConvexRepresentation
    (coeff : Routing tail head s terminal → ℝ) : Prop :=
  (∀ route, 0 ≤ coeff route) ∧
  (∑ route, coeff route = 1) ∧
  (∀ route, coeff route ≠ 0 → GraphTwoSidedGood route) ∧
  ∀ a,
    ∑ route,
      coeff route *
        (intRoutingLoad tail head demand route a : ℝ) =
      (fractionalLoad a : ℝ)

theorem graph_weighted_real_cost_eq
    (coeff : Routing tail head s terminal → ℝ)
    (hload : ∀ a,
      ∑ route,
        coeff route *
          (intRoutingLoad tail head demand route a : ℝ) =
        (fractionalLoad a : ℝ)) :
    ∑ route, coeff route * graphRoutingRealCost route =
      realFractionalCost := by
  unfold graphRoutingRealCost realFractionalCost
  calc
    (∑ route, coeff route *
        ∑ a, (arcCost a : ℝ) *
          (intRoutingLoad tail head demand route a : ℝ)) =
      ∑ route, ∑ a,
        coeff route *
          ((arcCost a : ℝ) *
            (intRoutingLoad tail head demand route a : ℝ)) := by
        apply Finset.sum_congr rfl
        intro route _
        rw [Finset.mul_sum]
    _ = ∑ a, ∑ route,
        coeff route *
          ((arcCost a : ℝ) *
            (intRoutingLoad tail head demand route a : ℝ)) := by
        rw [Finset.sum_comm]
    _ = ∑ a, (arcCost a : ℝ) *
        ∑ route,
          coeff route *
            (intRoutingLoad tail head demand route a : ℝ) := by
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro route _
      ring
    _ = ∑ a, (arcCost a : ℝ) * (fractionalLoad a : ℝ) := by
      apply Finset.sum_congr rfl
      intro a _
      rw [hload a]

/-- B15 quantified over the actual graph-routing type, rather than the
equivalent eight-choice encoding. -/
theorem conjectureTwo_graph_convex_hull_false :
    ¬ ∃ coeff : Routing tail head s terminal → ℝ,
      GraphTwoSidedConvexRepresentation coeff := by
  rintro ⟨coeff, hnonneg, hsum, hsupport, hload⟩
  have hterm :
      ∀ route : Routing tail head s terminal,
        60 * coeff route ≤ coeff route * graphRoutingRealCost route := by
    intro route
    by_cases hzero : coeff route = 0
    · simp [hzero]
    · have hgood := hsupport route hzero
      have hupper : ∀ a,
          intRoutingLoad tail head demand route a ≤
            fractionalLoad a + 15 := by
        intro a
        have ha := abs_le.mp (hgood a)
        omega
      have hcostInt :=
        every_upper_good_graph_routing_cost_ge_sixty route hupper
      have hcostReal : (60 : ℝ) ≤ graphRoutingRealCost route := by
        unfold graphRoutingRealCost
        exact_mod_cast hcostInt
      simpa [mul_comm] using
        mul_le_mul_of_nonneg_left hcostReal (hnonneg route)
  have hsumcost :
      ∑ route, 60 * coeff route ≤
        ∑ route, coeff route * graphRoutingRealCost route :=
    Finset.sum_le_sum fun route _ => hterm route
  have hleft :
      ∑ route, 60 * coeff route = (60 : ℝ) := by
    rw [← Finset.mul_sum, hsum]
    norm_num
  have hright :=
    graph_weighted_real_cost_eq coeff hload
  rw [hleft, hright, real_fractional_cost_exact] at hsumcost
  norm_num at hsumcost

/-- B16's displayed routing has the exact load vector from the appendix. -/
theorem displayed_routing_loads :
    let choice : Choice := fun
      | c1 => true
      | c2 => true
      | c3 => false
    encodedLoad choice st1 = 15 ∧
    encodedLoad choice st2 = 10 ∧
    encodedLoad choice su = 15 ∧
    encodedLoad choice uv = 15 ∧
    encodedLoad choice ut3 = 0 ∧
    encodedLoad choice vt1 = 0 ∧
    encodedLoad choice vw = 15 ∧
    encodedLoad choice wt2 = 0 ∧
    encodedLoad choice wt3 = 15 := by
  decide

/-- B16: Conjecture 1 holds on the cost-counterexample instance. -/
theorem conjectureOne_holds_on_instance :
    ∃ choice : Choice, TwoSidedGood choice := by
  refine ⟨fun
    | c1 => true
    | c2 => true
    | c3 => false, ?_⟩
  letI : Decidable (TwoSidedGood (fun
      | c1 => true
      | c2 => true
      | c3 => false)) :=
    Fintype.decidableForallFintype
  decide

/-- The exhaustive count quoted in the appendix: exactly four of eight
routings satisfy the two-sided box. -/
theorem exactly_four_two_sided_good :
    ((Finset.univ.filter TwoSidedGood).card : ℕ) = 4 := by
  letI : DecidablePred TwoSidedGood :=
    fun _ => Fintype.decidableForallFintype
  decide

end Msverify.EstablishedBounds.CostInstance

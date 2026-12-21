/-
Fractional joint feasibility at literal lower counts at most one.
See JointFractional.md. The unrestricted integer selection remains open.
-/
import Msverify.K3.Q2.LowLowerSlack
import Msverify.K3.Q2.Foundation
import Msverify.Foundations.K3Decomposition
import Msverify.Shared.IntegralPathDecomposition

namespace Msverify.K3.Q2.JointFractional

variable {V A : Type*}

/-- A single triple of real unit flows must meet all rows simultaneously.
The first two units are blue, and the third is red. -/
structure Feasible [Fintype A] [DecidableEq V] (tail head : A → V)
    (s : V) (t : Fin 3 → V) (T M : A → Prop) (L : A → ℤ) (y : Fin 3 → A → ℝ) : Prop where
  unit : ∀ i, RealSTFlow tail head s (t i) 1 (y i)
  lower : ∀ a, (L a : ℝ) ≤ y 0 a + y 1 a + y 2 a
  thin : ∀ a, T a → y 0 a + y 1 a + y 2 a ≤ 1
  mid : ∀ a, M a → y 0 a + y 1 a ≤ 1

/-- Strictness is required at each positive lower and each thin or mid
capacity. No individual commodity is required to be positive. -/
structure StrictFeasible [Fintype A] [DecidableEq V] (tail head : A → V)
    (s : V) (t : Fin 3 → V) (T M : A → Prop) (L : A → ℤ) (y : Fin 3 → A → ℝ) : Prop
    extends Feasible tail head s t T M L y where
  lower_strict : ∀ a, 0 < L a → (L a : ℝ) < y 0 a + y 1 a + y 2 a
  thin_strict : ∀ a, T a → y 0 a + y 1 a + y 2 a < 1
  mid_strict : ∀ a, M a → y 0 a + y 1 a < 1

/-- One actual path per label meets all required lower and capacity rows. -/
structure PathFeasible [DecidableEq A] (tail head : A → V)
    (s : V) (t : Fin 3 → V) (T M : A → Prop) (L : A → ℤ)
    (p : Routing tail head s t) : Prop where
  lower : ∀ a, L a ≤ (p 0).flow a + (p 1).flow a + (p 2).flow a
  thin : ∀ a, T a → (p 0).flow a + (p 1).flow a + (p 2).flow a ≤ 1
  mid : ∀ a, M a → (p 0).flow a + (p 1).flow a ≤ 1

variable [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]

/-- Split any integral source-to-two-terminal flow into the two labelled
unit paths. The destinations may be the same. -/
theorem two_paths (tail head : A → V) {s u v : V} {g : A → ℤ}
    (hdag : IsRankedDAG tail head) (hu : u ≠ s) (hv : v ≠ s)
    (hn : ∀ a, 0 ≤ g a)
    (hd : ∀ w, div tail head g w = endpointBalance s u 1 w + endpointBalance s v 1 w) :
    ∃ P : DirectedPath tail head s u, ∃ Q : DirectedPath tail head s v,
      ∀ a, P.flow a + Q.flow a = g a := by
  let t : Fin 2 → V := ![u, v]
  have hts (i : Fin 2) : t i ≠ s := by
    fin_cases i
    · exact hu
    · exact hv
  have hm : IntegralMultiflow tail head s t (fun _ => 1) g := by
    refine ⟨hn, fun w => ?_⟩
    rw [hd w, intMultiflowBalance, Fin.sum_univ_two]
    rfl
  obtain ⟨P, hP⟩ := exists_positive_directedPath tail head hdag
    (fun i => Int.zero_lt_one) hts hm 0
  have hres : ∀ w, div tail head (subtractPath tail head g P) w =
      endpointBalance s v 1 w := by
    intro w
    rw [div_subtractPath, hd]
    change endpointBalance s u 1 w + endpointBalance s v 1 w -
      endpointBalance s u 1 w = endpointBalance s v 1 w
    ring
  obtain ⟨Q, hQ⟩ := exists_directedPath_eq_integerUnitFlow tail head hv hdag _
    (subtractPath_nonneg tail head hn P hP) hres
  refine ⟨P, Q, fun a => ?_⟩
  rw [← hQ a, subtractPath]
  exact add_sub_cancel _ _

variable {tail head : A → V} {s : V} {t : Fin 3 → V}
variable {T M : A → Prop} {L : A → ℤ}

/-- Package three dependent paths without forgetting their labels. -/
def triple (P : DirectedPath tail head s (t 0)) (Q : DirectedPath tail head s (t 1))
    (R : DirectedPath tail head s (t 2)) : Routing tail head s t :=
  Fin.cases P (Fin.cases Q (Fin.cases R (fun i => Fin.elim0 i)))

/-- Incidence balance of one unit to each terminal. -/
def allBalance (s : V) (t : Fin 3 → V) (w : V) : ℤ :=
  endpointBalance s (t 0) 1 w + endpointBalance s (t 1) 1 w + endpointBalance s (t 2) 1 w

/-- The three path indicators summed without demand weights. -/
def pathLoad (p : Routing tail head s t) (a : A) : ℤ :=
  (p 0).flow a + (p 1).flow a + (p 2).flow a

omit [Fintype V] in
theorem div_pathLoad (p : Routing tail head s t) (w : V) :
    div tail head (pathLoad p) w = allBalance s t w := by
  change div tail head (fun a => (p 0).flow a + (p 1).flow a + (p 2).flow a) w = _
  have hsum : ∀ f g : A → ℤ, div tail head (fun a => f a + g a) w =
      div tail head f w + div tail head g w := by
    intro f g
    unfold div
    simp_rw [Finset.sum_add_distrib]
    ring
  rw [hsum (fun a => (p 0).flow a + (p 1).flow a) (p 2).flow,
      hsum (p 0).flow (p 1).flow, (p 0).div_flow, (p 1).div_flow, (p 2).div_flow]
  rfl

/-- A third path dominated by the carrier extends to a labelled triple
whose sum is exactly the prescribed carrier. -/
theorem extend_third {N : A → ℤ} (hdag : IsRankedDAG tail head)
    (hne : ∀ i, t i ≠ s)
    (hd : ∀ w, div tail head N w = allBalance s t w)
    (R : DirectedPath tail head s (t 2)) (hR : ∀ a, R.flow a ≤ N a) :
    ∃ p : Routing tail head s t, p 2 = R ∧ pathLoad p = N := by
  have hres : ∀ w, div tail head (subtractPath tail head N R) w =
      endpointBalance s (t 0) 1 w + endpointBalance s (t 1) 1 w := by
    intro w
    rw [div_subtractPath, hd, allBalance]
    ring
  obtain ⟨P, Q, hPQ⟩ := two_paths tail head (g := subtractPath tail head N R) hdag (hne 0) (hne 1)
    (fun a => sub_nonneg.mpr (hR a)) hres
  refine ⟨triple (t := t) P Q R, rfl, ?_⟩
  funext a
  change P.flow a + Q.flow a + R.flow a = N a
  rw [hPQ a, subtractPath, sub_add_cancel]

/-- Any nonnegative integral carrier with the three prescribed unit balances
splits completely into three labelled paths. -/
theorem three_paths {N : A → ℤ} (hdag : IsRankedDAG tail head)
    (hne : ∀ i, t i ≠ s) (hn : ∀ a, 0 ≤ N a)
    (hd : ∀ w, div tail head N w = allBalance s t w) :
    ∃ p : Routing tail head s t, pathLoad p = N := by
  have hm : IntegralMultiflow tail head s t (fun _ => 1) N := by
    refine ⟨hn, fun w => ?_⟩
    rw [hd w, intMultiflowBalance, Fin.sum_univ_three]
    rfl
  obtain ⟨R, hpos⟩ := exists_positive_directedPath tail head hdag
    (fun _ => Int.zero_lt_one) hne hm 2
  have hR : ∀ a, R.flow a ≤ N a := fun a =>
    sub_nonneg.mp (subtractPath_nonneg tail head hn R hpos a)
  obtain ⟨p, _, hload⟩ := extend_third hdag hne hd R hR
  exact ⟨p, hload⟩

omit [Fintype V] in
/-- Every feasible triple of actual paths is a feasible real point. -/
theorem PathFeasible.toFeasible {p : Routing tail head s t}
    (hp : PathFeasible tail head s t T M L p) :
    Feasible tail head s t T M L (fun i a => ((p i).flow a : ℝ)) := by
  constructor
  · intro i
    exact ⟨fun a => by dsimp; exact_mod_cast (p i).flow_nonneg a, (p i).real_div_flow⟩
  · intro a
    exact_mod_cast hp.lower a
  · intro a h
    exact_mod_cast hp.thin a h
  · intro a h
    exact_mod_cast hp.mid a h

/-- Each real unit flow has path weights and respects the unit box.
These path decompositions do not impose a joint distribution. -/
theorem Feasible.unit_paths {y : Fin 3 → A → ℝ}
    (h : Feasible tail head s t T M L y)
    (hdag : IsRankedDAG tail head) (hne : ∀ i, t i ≠ s) (i : Fin 3) :
    PathDecomposition tail head s (t i) 1 (y i) ∧ ∀ a, y i a ≤ 1 := by
  have hdec := (h.unit i).pathDecomposition tail head hdag (hne i) zero_le_one
  exact ⟨hdec, hdec.flow_le_value tail head⟩

/-- Conjectural abstract strict E1. The implication has no hypothesis about
the original real-flow window. It is stated here only as a proposition. -/
def StrictE1 (tail head : A → V) (s : V) (t : Fin 3 → V) : Prop :=
  IsRankedDAG tail head → (∀ i, t i ≠ s) → Function.Injective t →
  ∀ (T M : A → Prop) (L : A → ℤ),
    (∀ a, T a → ¬ M a) → (∀ a, L a = 0 ∨ L a = 1) → (∀ a, T a → L a = 0) →
    (∃ y, StrictFeasible tail head s t T M L y) →
    ∃ p, PathFeasible tail head s t T M L p

variable {I : K3Instance tail head}

open Foundation LowLowerSlack

/-- The original normalized point solves every labelled fractional row
simultaneously and strictly at all positive lowers, thin totals and mid
blue loads whenever all literal lower counts are at most one. -/
theorem normalized_strict
    (X : K3FractionalFlow tail head I)
    (hm : I.m = 1) (hq : I.q = 1) (hlo : ∀ a, X.undiscountedLower a ≤ 1) :
    StrictFeasible tail head I.source I.terminal X.Thin X.Mid X.undiscountedLower
      X.normalized := by
  have ht := graph_thin_strict_total X hm hq
  have hmid : ∀ a, X.Mid a → X.normalized 0 a + X.normalized 1 a < 1 :=
    fun a ha => graph_below_d2_strict_blue X hq a ha.2
  refine {
    unit := fun i => ⟨X.normalized_nonneg i, X.div_normalized i⟩
    lower := fun a => graph_low_lower_row X hm hq a (hlo a)
    thin := fun a ha => (ht a ha).le
    mid := fun a ha => (hmid a ha).le
    lower_strict := ?_
    thin_strict := ht
    mid_strict := hmid }
  intro a ha
  have hone : X.undiscountedLower a = 1 := le_antisymm (hlo a) (by omega)
  rw [hone, Int.cast_one]
  exact (graph_lower_one_normalized_total_bounds X hm hq a hone).1

/-- The literal normalized triple is strictly feasible in the labelled
flow polytope. It is also a feasible mixture separately for each label. -/
theorem exists_joint_fractional
    (X : K3FractionalFlow tail head I)
    (hm : I.m = 1) (hq : I.q = 1) (hlo : ∀ a, X.undiscountedLower a ≤ 1) :
    ∃ y, StrictFeasible tail head I.source I.terminal X.Thin X.Mid X.undiscountedLower y ∧
      (∀ i, PathDecomposition tail head I.source (I.terminal i) 1 (y i)) ∧
      (∀ i a, y i a ≤ 1) ∧
      (∀ a, X.undiscountedLower a = 0 ↔ y 0 a + y 1 a + y 2 a ≤ 1) := by
  have h := normalized_strict X hm hq hlo
  have hdec := h.toFeasible.unit_paths I.dag I.terminal_ne_source
  exact ⟨X.normalized, h, fun i => (hdec i).1, fun i => (hdec i).2,
    graph_lower_zero_iff_normalized_total_le_one X hm hq⟩

omit [Fintype V] [Fintype A] [DecidableEq A] in
theorem absorbed_eq_all (hq : I.q = 1) (w : V) :
    absorbedSupply tail head I w = allBalance I.source I.terminal w := by
  unfold absorbedSupply allBalance endpointBalance
  rw [hq]
  split_ifs <;> omega

/-- The precise three-path conversion for a *fixed* carrier and third path.
The lower, thin and mid rows all refer to this one triple. -/
theorem carrierPath_iff_triple
    (X : K3FractionalFlow tail head I) (hq : I.q = 1)
    (N : A → ℤ) (R : DirectedPath tail head I.source (I.terminal 2)) :
    CarrierPathFeasible X R N ↔
      ∃ p : Routing tail head I.source I.terminal,
        p 2 = R ∧ pathLoad p = N ∧
          PathFeasible tail head I.source I.terminal X.Thin X.Mid X.undiscountedLower p := by
  constructor
  · intro h
    obtain ⟨p, hR, hN⟩ := extend_third I.dag I.terminal_ne_source
      (fun w => (h.divergence w).trans (absorbed_eq_all hq w)) R h.path_le
    refine ⟨p, hR, hN, ?_⟩
    constructor
    · intro a
      change X.undiscountedLower a ≤ pathLoad p a
      rw [hN]
      exact h.lower a
    · intro a ha
      change pathLoad p a ≤ 1
      rw [hN]
      exact h.thin_cap a ha
    · intro a ha
      have hmid := h.mid_path_cap a ha
      rw [← hN, pathLoad, hR] at hmid
      exact le_of_add_le_add_right hmid
  · rintro ⟨p, rfl, rfl, hp⟩
    have hpath (a : A) : (p 2).flow a ≤ pathLoad p a :=
      le_add_of_nonneg_left (add_nonneg ((p 0).flow_nonneg a) ((p 1).flow_nonneg a))
    exact {
      nonneg := fun a => ((p 2).flow_nonneg a).trans (hpath a)
      lower := hp.lower
      path_le := hpath
      thin_cap := hp.thin
      mid_path_cap := fun a ha => add_le_add_left (hp.mid a ha) _
      divergence := fun w => (div_pathLoad p w).trans (absorbed_eq_all hq w).symm }

/-- The abstract strict-E1 selection statement would suffice for literal
low lowers when destinations are pairwise distinct. -/
theorem carrierPath_of_strictE1
    (X : K3FractionalFlow tail head I)
    (hm : I.m = 1) (hq : I.q = 1) (hlo : ∀ a, X.undiscountedLower a ≤ 1)
    (ht : Function.Injective I.terminal)
    (hyp : StrictE1 tail head I.source I.terminal) :
    ∃ N R, CarrierPathFeasible X R N := by
  have disj : ∀ a, X.Thin a → ¬ X.Mid a :=
    fun _ hthin hmid => (not_lt.mpr hmid.1) hthin
  have hbin : ∀ a, X.undiscountedLower a = 0 ∨ X.undiscountedLower a = 1 := by
    intro a
    have := X.undiscountedLower_nonneg a
    have := hlo a
    omega
  have hz : ∀ a, X.Thin a → X.undiscountedLower a = 0 := by
    intro a ha
    exact (graph_lower_zero_iff_normalized_total_le_one X hm hq a).mpr
      (graph_thin_strict_total X hm hq a ha).le
  obtain ⟨p, hp⟩ := hyp I.dag I.terminal_ne_source ht X.Thin X.Mid X.undiscountedLower
    disj hbin hz ⟨X.normalized, normalized_strict X hm hq hlo⟩
  exact ⟨pathLoad p, p 2, (carrierPath_iff_triple X hq _ _).mpr ⟨p, rfl, rfl, hp⟩⟩

open Msverify.FoundationWindow

/-- The three scalar boundary controls from LowLowerSlack.md. The upper
bound two can be tight, a lower of two can fail at the normalized point,
and strictness at a lower of zero cannot be required. -/
theorem scalar_controls :
    (lowerCount 1 5 4 3 0 1 (5 * 1) = 1 ∧ (0 : ℝ) + 1 + 1 = 2) ∧
    (lowerCount 1 5 4 3 1 (4 / 5) (5 * 0) = 2 ∧ (1 : ℝ) + 4 / 5 + 0 < 2) ∧
    (lowerCount 1 5 4 3 0 0 (5 * 0) = 0 ∧ (0 : ℝ) + 0 + 0 = 0) := by
  norm_num [lowerCount, rounded, lower, max_def]

end Msverify.K3.Q2.JointFractional

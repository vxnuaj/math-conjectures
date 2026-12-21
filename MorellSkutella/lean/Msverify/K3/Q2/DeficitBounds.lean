/-
# DeficitBounds.lean — exact Q2 deficit certificates

This module verifies four sharply separated facts.

* Q2-04: an independent arithmetic comparison from a finite-cap CAP-M1
  cut inequality to the stated baseline-deficit bound.  The full
  graph-level theorem is `finiteCap_deficit_bound_graph` in
  `Q2/Foundation.lean`.
* Q2-04x/Q2-05: the `nu3-ferry` tables are valid commodity flows; its
  designated cut has deficit two, while a cut with a fat exit shows why
  Q2-04 must explicitly be restricted to finite-cap cuts.
* Q2-06: one displayed `s`-to-`t3` path and integral `nu` vector satisfy
  every lower bound, finite upper bound, and divergence equation on the
  ferry instance; the corresponding original CAP-M1 carrier is explicitly
  decomposed into three unit paths.
* Q2-07: a second exact rational flow on a 21-vertex acyclic two-track
  graph has a finite-cap cut of deficit three.

The module contains no axiom and no `sorry`.  It does not itself
formalize CAP-M1 or the all-instance Hoffman theorem; those are connected
to Q2-04 in `Q2/Foundation.lean`.  It does not formalize general Q2/PC2
or the open question whether baseline deficits admit some absolute
constant bound.
-/
import Mathlib
import Msverify.Shared.Basic
import Msverify.Shared.DirectedCuts
import Msverify.K3.Core.SafetyAlgebra

namespace Msverify.K3.Q2.DeficitBounds

open Msverify
open Msverify.Safety

/-- Exact lower-count formula in the `m = q = 1` floor-chain regime. -/
def lowerCount (d1 d2 c x1 x2 x3 : ℚ) : ℤ :=
  max 0
    ⌈(xP 1 c (x1 / d1) (x2 / d2) x3
        + lWin (d1 - c) (d2 - c) (x1 / d1) (x2 / d2) - c) / c⌉

/-- Baseline deficit for a cut.  Thin exits have load `< d3`; mid exits
have load in `[d3,d2)`.  Fat exits are deliberately not subtracted. -/
def baselineDeficit {V A : Type*} [Fintype A] [DecidableEq A] [DecidableEq V]
    (tail head : A → V) (S : Finset V) (nlo : A → ℤ)
    (vertexSupply : V → ℤ) (load : A → ℚ) (d2 d3 : ℚ) : ℤ :=
  ∑ v ∈ S, vertexSupply v
    + ∑ a ∈ inCut tail head S, nlo a
    - ((outCut tail head S).filter (fun a => load a < d3)).card
    - ((outCut tail head S).filter
        (fun a => d3 ≤ load a ∧ load a < d2)).card

/-- A cut is finite-cap for the fixed-path `ν` system exactly when it has
no fat (`load ≥ d2`) exit. -/
def FiniteCapCut {V A : Type*} [Fintype A] [DecidableEq A] [DecidableEq V]
    (tail head : A → V) (S : Finset V) (load : A → ℚ) (d2 : ℚ) : Prop :=
  ∀ a ∈ outCut tail head S, load a < d2

/-- Q2-04's complete arithmetic step.  `hcarrier` and `hcap` are the
finite-cut consequences of a feasible CAP-M1 carrier at `q = 1`.
CAP-M1 itself remains a paper dependency and is not assumed globally. -/
theorem finiteCap_deficit_bound
    (b bTilde lowerIn capOut kt km sourceIn t3In v0 : ℤ)
    (hcarrier : bTilde + lowerIn ≤ capOut)
    (hcap : capOut ≤ kt + 2 * km)
    (hsupply : b = bTilde - sourceIn + t3In)
    (hdeficit : v0 = b + lowerIn - kt - km) :
    v0 ≤ km + t3In - sourceIn := by
  omega

/-! ## The `nu3-ferry` certificate (Q2-04x, Q2-05, Q2-06) -/

abbrev FerryVertex := Fin 14
abbrev FerryArc := Fin 24

/-- Exact open-regime decomposition for demands `(9,8,5)`:
`q=m=1`, `c=e2=e3=5`, `ρ1=4`, and `ρ2=3`. -/
theorem ferry_regime_data :
    (9 : ℚ) = 1 * 5 + 4 ∧
    (8 : ℚ) = 5 + 3 ∧
    0 ≤ (4 : ℚ) ∧ 4 < 5 ∧
    0 < (3 : ℚ) ∧ 3 < 5 := by
  norm_num

def ferryTail : FerryArc → FerryVertex :=
  fun a => match a.val with
    | 0 => 1 | 1 => 3 | 2 => 4 | 3 => 5 | 4 => 6 | 5 => 7
    | 6 => 8 | 7 => 9 | 8 => 0 | 9 => 0 | 10 => 0 | 11 => 2
    | 12 => 3 | 13 => 3 | 14 => 3 | 15 => 9 | 16 => 4 | 17 => 4
    | 18 => 6 | 19 => 6 | 20 => 8 | 21 => 8 | 22 => 11 | _ => 11

def ferryHead : FerryArc → FerryVertex :=
  fun a => match a.val with
    | 0 => 3 | 1 => 4 | 2 => 5 | 3 => 6 | 4 => 7 | 5 => 8
    | 6 => 9 | 7 => 11 | 8 => 1 | 9 => 2 | 10 => 12 | 11 => 13
    | 12 => 5 | 13 => 7 | 14 => 9 | 15 => 10 | 16 => 12 | 17 => 13
    | 18 => 12 | 19 => 13 | 20 => 12 | 21 => 13 | 22 => 12 | _ => 13

def ferryX1 : FerryArc → ℚ :=
  fun a => match a.val with
    | 0 => 8 | 1 => 2 | 2 => 0 | 3 => 2 | 4 => 0 | 5 => 2
    | 6 => 0 | 7 => 2 | 8 => 8 | 9 => 0 | 10 => 1 | 11 => 0
    | 12 => 2 | 13 => 2 | 14 => 2 | 15 => 0 | 16 => 2 | 17 => 0
    | 18 => 2 | 19 => 0 | 20 => 2 | 21 => 0 | 22 => 2 | _ => 0

def ferryX2 : FerryArc → ℚ :=
  fun a => match a.val with
    | 0 => 13/2 | 1 => 7/8 | 2 => 1/2 | 3 => 7/8
    | 4 => 1/2 | 5 => 7/8 | 6 => 1/2 | 7 => 43/8
    | 8 => 13/2 | 9 => 3/2 | 10 => 0 | 11 => 3/2
    | 12 => 3/8 | 13 => 3/8 | 14 => 39/8 | 15 => 0
    | 16 => 0 | 17 => 3/8 | 18 => 0 | 19 => 3/8
    | 20 => 0 | 21 => 3/8 | 22 => 0 | _ => 43/8

def ferryX3 : FerryArc → ℚ :=
  fun a => match a.val with
    | 0 => 5 | 1 => 5 | 2 => 5 | 3 => 5 | 4 => 5 | 5 => 5
    | 6 => 5 | 7 => 0 | 8 => 5 | 9 => 0 | 10 => 0 | 11 => 0
    | 12 => 0 | 13 => 0 | 14 => 0 | 15 => 5 | _ => 0

def ferryLoad (a : FerryArc) : ℚ := ferryX1 a + ferryX2 a + ferryX3 a

def ferryCommodity1Supply : FerryVertex → ℚ :=
  fun v => match v.val with | 0 => 9 | 12 => -9 | _ => 0

def ferryCommodity2Supply : FerryVertex → ℚ :=
  fun v => match v.val with | 0 => 8 | 13 => -8 | _ => 0

def ferryCommodity3Supply : FerryVertex → ℚ :=
  fun v => match v.val with | 0 => 5 | 10 => -5 | _ => 0

def ferrySupply : FerryVertex → ℤ :=
  fun v => match v.val with | 0 => 2 | 12 => -1 | 13 => -1 | _ => 0

def ferryComputedNlo (a : FerryArc) : ℤ :=
  lowerCount 9 8 5 (ferryX1 a) (ferryX2 a) (ferryX3 a)

def ferryNlo : FerryArc → ℤ :=
  fun a => match a.val with
    | 0 => 3 | 1 => 1 | 2 => 1 | 3 => 1 | 4 => 1
    | 5 => 1 | 6 => 1 | 8 => 3 | _ => 0

def ferryTarget : Finset FerryVertex := {3, 5, 7, 9, 10}
def ferryFatExitCut : Finset FerryVertex := {1}

/-- A topological rank for the ferry graph. -/
def ferryRank : FerryVertex → Nat :=
  fun v => match v.val with
    | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 2 | 4 => 3
    | 5 => 4 | 6 => 5 | 7 => 6 | 8 => 7 | 9 => 8
    | 11 => 9 | _ => 10

theorem ferry_graph_is_acyclic :
    ∀ a, ferryRank (ferryTail a) < ferryRank (ferryHead a) := by
  decide +kernel

theorem ferry_is_three_commodity_flow :
    (∀ v, div ferryTail ferryHead ferryX1 v = ferryCommodity1Supply v) ∧
    (∀ v, div ferryTail ferryHead ferryX2 v = ferryCommodity2Supply v) ∧
    (∀ v, div ferryTail ferryHead ferryX3 v = ferryCommodity3Supply v) ∧
    (∀ a, 0 ≤ ferryX1 a ∧ 0 ≤ ferryX2 a ∧ 0 ≤ ferryX3 a) := by
  decide +kernel

theorem ferry_arc_flow_bounds :
    ∀ a, ferryX1 a ≤ 9 ∧ ferryX2 a ≤ 8 ∧ ferryX3 a ≤ 5 := by
  decide +kernel

theorem ferry_nlo_exact : ∀ a, ferryComputedNlo a = ferryNlo a := by
  intro a
  fin_cases a <;>
    norm_num [ferryComputedNlo, ferryNlo, lowerCount, xP, lWin,
      ferryX1, ferryX2, ferryX3]

theorem ferry_target_cut_arcs :
    inCut ferryTail ferryHead ferryTarget = {0, 2, 4, 6} ∧
    outCut ferryTail ferryHead ferryTarget = {1, 3, 5, 7} := by
  decide +kernel

theorem ferry_fat_cut_arcs :
    inCut ferryTail ferryHead ferryFatExitCut = {8} ∧
    outCut ferryTail ferryHead ferryFatExitCut = {0} := by
  decide +kernel

/-- Q2-05: the finite-cap ferry cut has `v₀ = 2`. -/
theorem ferry_deficit_two :
    FiniteCapCut ferryTail ferryHead ferryTarget ferryLoad 8 ∧
    baselineDeficit ferryTail ferryHead ferryTarget ferryNlo
      ferrySupply ferryLoad 8 5 = 2 := by
  obtain ⟨hin, hout⟩ := ferry_target_cut_arcs
  constructor
  · intro a ha
    rw [hout] at ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with h | h | h | h <;> subst a <;>
      norm_num [ferryLoad, ferryX1, ferryX2, ferryX3]
  · simp only [baselineDeficit, hin, hout]
    decide +kernel

/-- Q2-04x: without the finite-cap hypothesis, the literal per-cut bound
is false.  On `{o0}` the unique exit is fat, `v₀ = 3`, and the proposed
right-hand side is zero. -/
theorem unrestricted_deficit_bound_counterexample :
    ¬ FiniteCapCut ferryTail ferryHead ferryFatExitCut ferryLoad 8 ∧
    baselineDeficit ferryTail ferryHead ferryFatExitCut ferryNlo
      ferrySupply ferryLoad 8 5 = 3 := by
  obtain ⟨hin, hout⟩ := ferry_fat_cut_arcs
  constructor
  · intro h
    have hfat := h 0 (by simp [hout])
    norm_num [ferryLoad, ferryX1, ferryX2, ferryX3] at hfat
  · simp only [baselineDeficit, hin, hout]
    decide +kernel

/-- The literal right side of Q2-04 on the fat-exit cut. -/
def ferryFatCutClaimedRHS : ℤ :=
  ((outCut ferryTail ferryHead ferryFatExitCut).filter
      (fun a => 5 ≤ ferryLoad a ∧ ferryLoad a < 8)).card
    + (if (10 : FerryVertex) ∈ ferryFatExitCut then 1 else 0)
    - (if (0 : FerryVertex) ∈ ferryFatExitCut then 1 else 0)

/-- Direct formal failure of the unrestricted Q2-04 inequality:
the left side is three and the claimed right side is zero. -/
theorem unrestricted_deficit_inequality_is_false :
    ferryFatCutClaimedRHS = 0 ∧
    ¬ baselineDeficit ferryTail ferryHead ferryFatExitCut ferryNlo
      ferrySupply ferryLoad 8 5 ≤ ferryFatCutClaimedRHS := by
  decide +kernel

def ferryPi : FerryArc → ℤ :=
  fun a => match a.val with
    | 0 => 1 | 1 => 1 | 2 => 1 | 3 => 1 | 4 => 1
    | 5 => 1 | 6 => 1 | 8 => 1 | 15 => 1 | _ => 0

def ferryPathSupply : FerryVertex → ℤ :=
  fun v => match v.val with | 0 => 1 | 10 => -1 | _ => 0

def ferryNu : FerryArc → ℤ :=
  fun a => match a.val with
    | 0 => 2 | 1 => 1 | 3 => 1 | 8 => 2
    | 12 => 1 | 16 => 1 | 19 => 1 | _ => 0

def ferryFixedLower (a : FerryArc) : ℤ :=
  max 0 (ferryNlo a - ferryPi a)

/-- The support of `ferryPi` is exactly the displayed contiguous arc
sequence `8,0,1,2,3,4,5,6,15`, from `s` to `t3`. -/
theorem ferry_pi_is_displayed_path :
    ferryTail 8 = 0 ∧
    ferryHead 8 = ferryTail 0 ∧
    ferryHead 0 = ferryTail 1 ∧
    ferryHead 1 = ferryTail 2 ∧
    ferryHead 2 = ferryTail 3 ∧
    ferryHead 3 = ferryTail 4 ∧
    ferryHead 4 = ferryTail 5 ∧
    ferryHead 5 = ferryTail 6 ∧
    ferryHead 6 = ferryTail 15 ∧
    ferryHead 15 = 10 ∧
    (∀ a, ferryPi a = 1 ↔
      a = 8 ∨ a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨
      a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 15) := by
  decide

/-- Q2-06: direct finite certificate for PC2 on `nu3-ferry`.  The first
line verifies the path divergence.  The remaining lines are precisely
the fixed-path lower bounds, thin/mid caps, and `ν` divergence. -/
theorem ferry_pc2_certificate :
    (∀ v, div ferryTail ferryHead ferryPi v = ferryPathSupply v) ∧
    (∀ a, 0 ≤ ferryNu a) ∧
    (∀ a, ferryFixedLower a ≤ ferryNu a) ∧
    (∀ a, ferryLoad a < 5 → ferryNu a ≤ 1 - ferryPi a) ∧
    (∀ a, 5 ≤ ferryLoad a ∧ ferryLoad a < 8 → ferryNu a ≤ 1) ∧
    (∀ v, div ferryTail ferryHead ferryNu v = ferrySupply v) := by
  decide +kernel

def ferryP1 : FerryArc → ℤ :=
  fun a => match a.val with
    | 0 => 1 | 1 => 1 | 8 => 1 | 16 => 1 | _ => 0

def ferryP2 : FerryArc → ℤ :=
  fun a => match a.val with
    | 0 => 1 | 3 => 1 | 8 => 1 | 12 => 1 | 19 => 1 | _ => 0

def ferryTildeN (a : FerryArc) : ℤ :=
  ferryNu a + ferryPi a

def ferryTildeSupply : FerryVertex → ℤ :=
  fun v => match v.val with
    | 0 => 3 | 10 => -1 | 12 => -1 | 13 => -1 | _ => 0

theorem ferry_p1_is_displayed_path :
    ferryTail 8 = 0 ∧
    ferryHead 8 = ferryTail 0 ∧
    ferryHead 0 = ferryTail 1 ∧
    ferryHead 1 = ferryTail 16 ∧
    ferryHead 16 = 12 ∧
    (∀ a, ferryP1 a = 1 ↔
      a = 8 ∨ a = 0 ∨ a = 1 ∨ a = 16) := by
  decide +kernel

theorem ferry_p2_is_displayed_path :
    ferryTail 8 = 0 ∧
    ferryHead 8 = ferryTail 0 ∧
    ferryHead 0 = ferryTail 12 ∧
    ferryHead 12 = ferryTail 3 ∧
    ferryHead 3 = ferryTail 19 ∧
    ferryHead 19 = 13 ∧
    (∀ a, ferryP2 a = 1 ↔
      a = 8 ∨ a = 0 ∨ a = 12 ∨ a = 3 ∨ a = 19) := by
  decide +kernel

/-- Q2-06 in the original carrier/decomposition language.  `ferryTildeN`
is CAP-M1 feasible, decomposes into the two displayed residual paths and
the displayed `t3` path, and every mid arc with value two lies on that
`t3` path. -/
theorem ferry_pc2_decomposition_certificate :
    (∀ v, div ferryTail ferryHead ferryTildeN v =
      ferryTildeSupply v) ∧
    (∀ a, 0 ≤ ferryTildeN a) ∧
    (∀ a, ferryNlo a ≤ ferryTildeN a) ∧
    (∀ a, ferryLoad a < 5 → ferryTildeN a ≤ 1) ∧
    (∀ a, 5 ≤ ferryLoad a ∧ ferryLoad a < 8 →
      ferryTildeN a ≤ 2) ∧
    (∀ a, ferryTildeN a = ferryP1 a + ferryP2 a + ferryPi a) ∧
    (∀ a, 5 ≤ ferryLoad a ∧ ferryLoad a < 8 ∧ ferryTildeN a = 2 →
      ferryPi a = 1) := by
  decide +kernel

/-! ## Exact deficit-three flow realization (Q2-07) -/

abbrev Deficit3Vertex := Fin 21
abbrev Deficit3Arc := Fin 27

/-- Exact open-regime decomposition for demands `(9,9,5)`:
`q=m=1`, `c=e2=e3=5`, and `ρ1=ρ2=4`. -/
theorem deficit3_regime_data :
    (9 : ℚ) = 1 * 5 + 4 ∧
    (9 : ℚ) = 5 + 4 ∧
    0 ≤ (4 : ℚ) ∧ 4 < 5 ∧
    0 < (4 : ℚ) ∧ 4 < 5 := by
  norm_num

def deficit3Tail : Deficit3Arc → Deficit3Vertex :=
  fun a => match a.val with
    | 0 => 0 | 1 => 0 | 2 => 9 | 3 => 10 | 4 => 10
    | 5 => 1 | 6 => 11 | 7 => 11 | 8 => 2 | 9 => 3
    | 10 => 3 | 11 => 12 | 12 => 13 | 13 => 13 | 14 => 4
    | 15 => 14 | 16 => 14 | 17 => 5 | 18 => 6 | 19 => 6
    | 20 => 15 | 21 => 7 | 22 => 7 | 23 => 16 | _ => 17

def deficit3Head : Deficit3Arc → Deficit3Vertex :=
  fun a => match a.val with
    | 0 => 10 | 1 => 1 | 2 => 10 | 3 => 2 | 4 => 11
    | 5 => 2 | 6 => 3 | 7 => 12 | 8 => 3 | 9 => 13
    | 10 => 4 | 11 => 13 | 12 => 5 | 13 => 14 | 14 => 5
    | 15 => 6 | 16 => 15 | 17 => 6 | 18 => 16 | 19 => 7
    | 20 => 16 | 21 => 17 | 22 => 8 | 23 => 17
    | 24 => 18 | 25 => 19 | _ => 20

def deficit3X1 : Deficit3Arc → ℚ :=
  fun a => match a.val with
    | 0 => 251/50 | 1 => 199/50 | 2 => 0 | 3 => 251/50
    | 4 => 0 | 5 => 199/50 | 6 => 0 | 7 => 0 | 8 => 9
    | 9 => 9 | 10 => 0 | 11 => 0 | 12 => 632/125
    | 13 => 493/125 | 14 => 0 | 15 => 0 | 16 => 493/125
    | 17 => 632/125 | 18 => 251/50 | 19 => 9/250
    | 20 => 493/125 | 21 => 9/250 | 22 => 0 | 23 => 2241/250
    | 24 => 9 | _ => 0

def deficit3X2 : Deficit3Arc → ℚ :=
  fun a => match a.val with
    | 0 => 9 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 9
    | 5 => 0 | 6 => 449/50 | 7 => 1/50 | 8 => 0
    | 9 => 449/50 | 10 => 0 | 11 => 1/50 | 12 => 21/10
    | 13 => 69/10 | 14 => 0 | 15 => 69/10 | 16 => 0
    | 17 => 21/10 | 18 => 9 | 19 => 0 | 20 => 0
    | 21 => 0 | 22 => 0 | 23 => 9 | 24 => 0 | 25 => 9 | _ => 0

def deficit3X3 : Deficit3Arc → ℚ :=
  fun a => match a.val with
    | 0 => 5 | 1 => 0 | 2 => 0 | 3 => 99/25 | 4 => 26/25
    | 5 => 0 | 6 => 0 | 7 => 26/25 | 8 => 99/25
    | 9 => 26/25 | 10 => 73/25 | 11 => 26/25 | 12 => 0
    | 13 => 52/25 | 14 => 73/25 | 15 => 52/25 | 16 => 0
    | 17 => 73/25 | 18 => 0 | 19 => 5 | 20 => 0
    | 21 => 5 | 22 => 0 | 23 => 0 | 24 => 0 | 25 => 0 | _ => 5

def deficit3Load (a : Deficit3Arc) : ℚ :=
  deficit3X1 a + deficit3X2 a + deficit3X3 a

def deficit3Commodity1Supply : Deficit3Vertex → ℚ :=
  fun v => match v.val with | 0 => 9 | 18 => -9 | _ => 0

def deficit3Commodity2Supply : Deficit3Vertex → ℚ :=
  fun v => match v.val with | 0 => 9 | 19 => -9 | _ => 0

def deficit3Commodity3Supply : Deficit3Vertex → ℚ :=
  fun v => match v.val with | 0 => 5 | 20 => -5 | _ => 0

def deficit3Supply : Deficit3Vertex → ℤ :=
  fun v => match v.val with | 0 => 2 | 18 => -1 | 19 => -1 | _ => 0

def deficit3ComputedNlo (a : Deficit3Arc) : ℤ :=
  lowerCount 9 9 5 (deficit3X1 a) (deficit3X2 a) (deficit3X3 a)

def deficit3Nlo : Deficit3Arc → ℤ :=
  fun a => match a.val with
    | 0 => 3 | 3 => 1 | 4 => 1 | 8 => 1 | 9 => 3
    | 13 => 1 | 15 => 1 | 17 => 1 | 18 => 2
    | 19 => 1 | 21 => 1 | 23 => 2 | _ => 0

def deficit3Target : Finset Deficit3Vertex :=
  Finset.univ.filter (fun v => 9 ≤ v.val)

/-- Layer rank witnessing acyclicity of the two-track graph. -/
def deficit3Rank : Deficit3Vertex → Nat :=
  fun v => match v.val with
    | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4
    | 5 => 5 | 6 => 6 | 7 => 7 | 8 => 8 | 9 => 0
    | 10 => 1 | 11 => 2 | 12 => 3 | 13 => 4 | 14 => 5
    | 15 => 6 | 16 => 7 | 17 => 8 | _ => 9

theorem deficit3_graph_is_acyclic :
    ∀ a, deficit3Rank (deficit3Tail a) < deficit3Rank (deficit3Head a) := by
  decide

theorem deficit3_is_three_commodity_flow :
    (∀ v, div deficit3Tail deficit3Head deficit3X1 v =
      deficit3Commodity1Supply v) ∧
    (∀ v, div deficit3Tail deficit3Head deficit3X2 v =
      deficit3Commodity2Supply v) ∧
    (∀ v, div deficit3Tail deficit3Head deficit3X3 v =
      deficit3Commodity3Supply v) ∧
    (∀ a, 0 ≤ deficit3X1 a ∧ 0 ≤ deficit3X2 a ∧ 0 ≤ deficit3X3 a) := by
  decide +kernel

theorem deficit3_arc_flow_bounds :
    ∀ a, deficit3X1 a ≤ 9 ∧ deficit3X2 a ≤ 9 ∧ deficit3X3 a ≤ 5 := by
  decide +kernel

theorem deficit3_nlo_exact : ∀ a, deficit3ComputedNlo a = deficit3Nlo a := by
  intro a
  fin_cases a <;>
    norm_num [deficit3ComputedNlo, deficit3Nlo, lowerCount, xP, lWin,
      deficit3X1, deficit3X2, deficit3X3]

theorem deficit3_target_cut_arcs :
    inCut deficit3Tail deficit3Head deficit3Target = {0, 9, 18, 21} ∧
    outCut deficit3Tail deficit3Head deficit3Target = {3, 6, 12, 15} := by
  decide +kernel

theorem deficit3_crossing_data :
    (∑ a ∈ inCut deficit3Tail deficit3Head deficit3Target,
      deficit3Nlo a) = 9 ∧
    ((outCut deficit3Tail deficit3Head deficit3Target).filter
      (fun a => deficit3Load a < 5)).card = 0 ∧
    ((outCut deficit3Tail deficit3Head deficit3Target).filter
      (fun a => 5 ≤ deficit3Load a ∧ deficit3Load a < 9)).card = 4 := by
  obtain ⟨hin, hout⟩ := deficit3_target_cut_arcs
  simp only [hin, hout]
  decide +kernel

/-- Q2-07: a genuine finite-cap DAG-flow cut with `v₀ = 3`. -/
theorem deficit3_flow_counterexample :
    FiniteCapCut deficit3Tail deficit3Head deficit3Target deficit3Load 9 ∧
    baselineDeficit deficit3Tail deficit3Head deficit3Target
      deficit3Nlo deficit3Supply deficit3Load 9 5 = 3 := by
  obtain ⟨hin, hout⟩ := deficit3_target_cut_arcs
  constructor
  · intro a ha
    rw [hout] at ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with h | h | h | h <;> subst a <;>
      norm_num [deficit3Load, deficit3X1, deficit3X2, deficit3X3]
  · simp only [baselineDeficit, hin, hout]
    decide +kernel

end Msverify.K3.Q2.DeficitBounds

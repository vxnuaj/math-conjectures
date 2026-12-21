/-
# Location.lean — Stage 2 / B17

Logical composition of the internally verified fixed-commodity bounds with
explicit planar and series-parallel boundary premises.  The graph-class
theorems remain external propositions; they are not installed as axioms.
-/
import Msverify.EstablishedBounds.General

namespace Msverify.EstablishedBounds

open Msverify.ExternalInputs

variable {V A : Type*} [Fintype V] [Fintype A]
variable [DecidableEq V] [DecidableEq A]
variable (tail head : A → V)

/-- Exact threshold formulation of a Conjecture 1 counterexample. -/
def IsRoutingCounterexample {m : ℕ}
    (s : V) (terminal : Fin m → V)
    (demand : Fin m → ℝ) (commodity : Fin m → A → ℝ)
    (dmax : ℝ) : Prop :=
  ¬ HasRoutingWithin tail head s terminal demand commodity dmax

/-- B17, one-commodity exclusion. -/
theorem no_k1_counterexample
    (s : V) (terminal : Fin 1 → V)
    (demand : Fin 1 → ℝ) (commodity : Fin 1 → A → ℝ)
    (hpositive : ∀ i, 0 < demand i)
    (hdec : ∀ i,
      PathDecomposition tail head s (terminal i)
        (demand i) (commodity i)) :
    ¬ IsRoutingCounterexample tail head s terminal demand commodity
      (demand 0) := by
  exact not_not_intro
    (conjectureOne_k1 tail head s terminal demand commodity
      hpositive hdec)

/-- B17, two-commodity exclusion. -/
theorem no_k2_counterexample
    (s : V) (terminal : Fin 2 → V)
    (demand : Fin 2 → ℝ) (commodity : Fin 2 → A → ℝ)
    (hdag : IsRankedDAG tail head)
    (hpositive : ∀ i, 0 < demand i)
    (hsorted : Antitone demand)
    (hdec : ∀ i,
      PathDecomposition tail head s (terminal i)
        (demand i) (commodity i))
    (hE03 : PublishedMS4ForDAG tail head s terminal) :
    ¬ IsRoutingCounterexample tail head s terminal demand commodity
      (demand 0) := by
  exact not_not_intro
    (conjectureOne_k2 tail head s terminal demand commodity
      hdag hpositive hsorted hdec hE03)

/-- Any counterexample with at least two commodities must fail the
chain-tail hypothesis from B04. -/
theorem counterexample_not_chainTail {n : ℕ}
    (s : V) (terminal : Fin (n + 2) → V)
    (demand : Fin (n + 2) → ℝ)
    (commodity : Fin (n + 2) → A → ℝ)
    (hdag : IsRankedDAG tail head)
    (hpositive : ∀ i, 0 < demand i)
    (hsorted : Antitone demand)
    (hdec : ∀ i,
      PathDecomposition tail head s (terminal i)
        (demand i) (commodity i))
    (hE03 : PublishedMS4ForDAG tail head s terminal)
    (hcounter :
      IsRoutingCounterexample tail head s terminal demand commodity
        (demand 0)) :
    ¬ PositiveDivisibilityChain
      (fun i : Fin (n + 1) => demand i.succ) := by
  intro htail
  exact hcounter
    (conjectureOne_of_chainTail tail head s terminal demand commodity
      hdag hpositive hsorted hdec htail hE03)

/-- A routing theorem for any graph class excludes counterexamples in that
class.  This is the exact logical use made of E07 and E08. -/
theorem counterexample_not_graphClass {m : ℕ}
    (s : V) (terminal : Fin m → V)
    (demand : Fin m → ℝ) (commodity : Fin m → A → ℝ)
    (dmax : ℝ) (GraphClass : Prop)
    (hclass : GraphClass →
      HasRoutingWithin tail head s terminal demand commodity dmax)
    (hcounter :
      IsRoutingCounterexample tail head s terminal demand commodity
        dmax) :
    ¬ GraphClass := by
  intro hmember
  exact hcounter (hclass hmember)

/-- General part of B17 for every `k ≥ 2`: a counterexample fails the
chain-tail condition and lies outside both externally certified graph
classes.  Together with `no_k1_counterexample` and `no_k2_counterexample`,
this yields the stated `k ≥ 3` restriction. -/
theorem general_counterexample_location {n : ℕ}
    (s : V) (terminal : Fin (n + 2) → V)
    (demand : Fin (n + 2) → ℝ)
    (commodity : Fin (n + 2) → A → ℝ)
    (Planar SeriesParallel : Prop)
    (hdag : IsRankedDAG tail head)
    (hpositive : ∀ i, 0 < demand i)
    (hsorted : Antitone demand)
    (hdec : ∀ i,
      PathDecomposition tail head s (terminal i)
        (demand i) (commodity i))
    (hE03 : PublishedMS4ForDAG tail head s terminal)
    (hE07 : Planar →
      HasRoutingWithin tail head s terminal demand commodity (demand 0))
    (hE08 : SeriesParallel →
      HasRoutingWithin tail head s terminal demand commodity (demand 0))
    (hcounter :
      IsRoutingCounterexample tail head s terminal demand commodity
        (demand 0)) :
    (¬ PositiveDivisibilityChain
      (fun i : Fin (n + 1) => demand i.succ)) ∧
    (¬ Planar) ∧
    (¬ SeriesParallel) := by
  exact
    ⟨counterexample_not_chainTail tail head s terminal demand commodity
        hdag hpositive hsorted hdec hE03 hcounter,
      counterexample_not_graphClass tail head s terminal demand commodity
        (demand 0) Planar hE07 hcounter,
      counterexample_not_graphClass tail head s terminal demand commodity
        (demand 0) SeriesParallel hE08 hcounter⟩

/-- B17's complete three-commodity location statement.  `Planar` and
`SeriesParallel` are arbitrary exact graph-class propositions, and their
two routing implications are the explicit E07/E08 premises.

The last two conjuncts are the precise, non-overclaiming meaning of
"optimal excess lies in `(0,dmin/3]`": no route works at error `dmax`, but
one does work at error `dmax + dmin/3`. -/
theorem k3_counterexample_location
    (s : V) (terminal : Fin 3 → V)
    (demand : Fin 3 → ℝ) (commodity : Fin 3 → A → ℝ)
    (Planar SeriesParallel : Prop)
    (hdag : IsRankedDAG tail head)
    (hpositive : ∀ i, 0 < demand i)
    (hsorted : Antitone demand)
    (hdec : ∀ i,
      PathDecomposition tail head s (terminal i)
        (demand i) (commodity i))
    (hE03 : PublishedMS4ForDAG tail head s terminal)
    (hE07 : Planar →
      HasRoutingWithin tail head s terminal demand commodity (demand 0))
    (hE08 : SeriesParallel →
      HasRoutingWithin tail head s terminal demand commodity (demand 0))
    (hcounter :
      IsRoutingCounterexample tail head s terminal demand commodity
        (demand 0)) :
    (¬ RealDivides (demand 2) (demand 1)) ∧
    (¬ Planar) ∧
    (¬ SeriesParallel) ∧
    IsRoutingCounterexample tail head s terminal demand commodity
      (demand 0) ∧
    HasRoutingWithin tail head s terminal demand commodity
      (demand 0 + demand 2 / 3) := by
  refine ⟨?_, ?_, ?_, hcounter, ?_⟩
  · exact openRegime_not_dvd tail head s terminal demand commodity
      hdag hpositive hsorted hdec hE03 hcounter
  · intro hp
    exact hcounter (hE07 hp)
  · intro hsp
    exact hcounter (hE08 hsp)
  · exact k3WithinDminThird tail head s terminal demand commodity
      hdag hpositive hsorted hdec hE03

end Msverify.EstablishedBounds

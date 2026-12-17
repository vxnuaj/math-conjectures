/-
# OpenFaces.lean — exact statement registry for Stage 3 / K43--K45

This module defines the three propositions open in the Stage 3 ledger.
ForcedFull.lean now addresses K44. This registry introduces no axioms.

K46 is deliberately not represented by a proposition: the historical
"excursion/backward-mass bound" never defined its carrier/cut selection or
the quantity `bwd`.  It is retired as an unformulated proof mechanism in
the accompanying Markdown note, not silently converted into a theorem.
-/
import Msverify.K3.Core.ThinCoLocation
import Msverify.K3.Core.T3Reduction

namespace Msverify

variable {V A : Type*} [Fintype V] [Fintype A]
variable [DecidableEq V] [DecidableEq A]
variable {tail head : A → V}
variable {I : K3Instance tail head}

/-- Exact simultaneous data sought by K43.  The carrier and first two
paths are selected together through `ThinPairControl`; the third path must
share no thin arc with either of them. -/
structure PiThinAvoidanceData
    (X : K3FractionalFlow tail head I) where
  pair : ThinPairControl X
  thirdPath :
    DirectedPath tail head I.source (I.terminal 2)
  thin_total_le_one :
    ∀ a, X.Thin a →
      pair.firstPath.flow a +
          pair.secondPath.flow a +
          thirdPath.flow a ≤ 1

/-- **K43 exact open proposition.**  It is scoped to decomposed,
open-regime instances with `m ≥ 2`; no sequential choice of `(n,Q,R)` is
fixed in advance. -/
def K43PiThinAvoidance
    (X : K3FractionalFlow tail head I) : Prop :=
  (∀ i,
    PathDecomposition tail head I.source (I.terminal i)
      (I.demand i) (X.commodity i)) →
  I.OpenRegime →
  (2 : ℤ) ≤ I.m →
  Nonempty (PiThinAvoidanceData X)

/-- An arc is *forced full* only when the carrier class is nonempty and
every ordinary FINAL-CAP carrier takes the full flow value `q+1` there.
Thus "feasible" means exactly: nonnegative, above the undiscounted lower
window, capped by one on thin arcs, and of divergence `lowerSupply`.
Including nonemptiness prevents vacuous forcedness. -/
def OrdinaryForcedFullAt
    (X : K3FractionalFlow tail head I) (a : A) : Prop :=
  Nonempty (ThinCappedCarrier X (lowerSupply tail head I)) ∧
  ∀ C : ThinCappedCarrier X (lowerSupply tail head I),
    C.carrier a = I.q + 1

/-- **K44 exact proposition, ordinary `m ≥ 2` form.**  Every genuinely
forced-full arc should have enough fractional load to make a `Q`--`R`
co-location upper-safe.  K41 refutes only the historical cycle proof of
this predicate, not this predicate itself. -/
def K44ForcedFullSafety
    (X : K3FractionalFlow tail head I) : Prop :=
  (∀ i,
    PathDecomposition tail head I.source (I.terminal i)
      (I.demand i) (X.commodity i)) →
  I.OpenRegime →
  (2 : ℤ) ≤ I.m →
  ∀ a, OrdinaryForcedFullAt X a → I.d2 ≤ X.aggregate a

/-- The exact native selection data with every T3 row except the triple
row.  Paths are stored directly, so this proposition has no hidden
flow-to-path extraction premise. -/
structure T3WithoutTriple
    (X : K3FractionalFlow tail head I) where
  carrier : A → ℤ
  carrier_nonneg : ∀ a, 0 ≤ carrier a
  carrier_div :
    ∀ v, div tail head carrier v = lowerSupply tail head I v
  firstPath :
    DirectedPath tail head I.source (I.terminal 0)
  secondPath :
    DirectedPath tail head I.source (I.terminal 1)
  thirdPath :
    DirectedPath tail head I.source (I.terminal 2)
  lower_row : ∀ a,
    X.roundedAggregate a + X.lowerWindow a - I.c ≤
      I.c * (carrier a : ℝ) +
        I.e3 * (thirdPath.flow a : ℝ)
  domination_row : ∀ a,
    firstPath.flow a + secondPath.flow a ≤ carrier a
  full_value_row : ∀ a,
    carrier a - firstPath.flow a - secondPath.flow a ≤ I.q - 1
  first_second_row : ∀ a,
    X.aggregate a < I.d2 →
      firstPath.flow a + secondPath.flow a ≤ 1
  first_third_row : ∀ a,
    X.aggregate a < I.d3 →
      firstPath.flow a + thirdPath.flow a ≤ 1
  second_third_row : ∀ a,
    X.aggregate a < I.d2 + I.d3 - I.d1 →
      secondPath.flow a + thirdPath.flow a ≤ 1

/-- The same data with the missing discretionary triple row added. -/
structure T3TripleSafeSelection
    (X : K3FractionalFlow tail head I) where
  base : T3WithoutTriple X
  triple_row : ∀ a,
    X.aggregate a < I.d2 + I.d3 →
      base.firstPath.flow a +
          base.secondPath.flow a +
          base.thirdPath.flow a ≤ 2

/-- **K45 exact open proposition.**  Whenever all non-triple native rows
can be met, the four labelled objects may be reselected jointly so that
the triple row is met as well.  The output need not reuse the input
selection; this avoids a hidden sequential-choice strengthening. -/
def K45DiscretionaryTripleClosure
    (X : K3FractionalFlow tail head I) : Prop :=
  (∀ i,
    PathDecomposition tail head I.source (I.terminal i)
      (I.demand i) (X.commodity i)) →
  I.OpenRegime →
  Nonempty (T3WithoutTriple X) →
  Nonempty (T3TripleSafeSelection X)

end Msverify

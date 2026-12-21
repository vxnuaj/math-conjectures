/-
# ExternalInputs.lean — honest interfaces for Stage 0

This module does not install any external theorem as an axiom.

It formalizes:
* the exact finite bounded-transshipment and cut predicates for E02;
* necessity and sufficiency of the finite E02 cut inequalities;
* the exact integer s-t decision predicates for E01 and both directions
  of integral max-flow/min-cut;
* the separate reduction of E01 to an explicit E02 sufficiency hypothesis;
* statement interfaces for E03 (MS4) and E10 (Liu--Reis);
* reusable conclusion predicates for the remaining published bounds.

`GaleHoffmanSufficiency` is a proposition proved below by
`galeHoffmanSufficiency`. The common-DAG instance of `MorellSkutella4`
is proved in EstablishedBounds/Aggregate.lean via Chain.lean.
`LiuReisStatement` is only an interface in this module.
-/
import Msverify.Shared.IntegralTransshipment

namespace Msverify.ExternalInputs

open Msverify

section NetworkFlows

variable {V A : Type*} [Fintype V] [Fintype A]
variable [DecidableEq V] (tail head : A → V)

/-- Feasibility of an integral bounded transshipment, with the repository's
outflow-minus-inflow divergence convention. -/
def BoundedTransshipment (ell upper : A → ℤ) (b : V → ℤ) (n : A → ℤ) : Prop :=
  (∀ a, ell a ≤ n a ∧ n a ≤ upper a) ∧
    ∀ v, div tail head n v = b v

/-- The exact finite-upper Gale--Hoffman cut condition used in E02. -/
def HoffmanCutCondition (ell upper : A → ℤ) (b : V → ℤ) : Prop :=
  ∀ S : Finset V,
    (∑ v ∈ S, b v) ≤
      (∑ a ∈ outCut tail head S, upper a) -
        ∑ a ∈ inCut tail head S, ell a

omit [Fintype V] in
/-- Necessity in E02. This is proved, not assumed. -/
theorem boundedTransshipment_implies_cutCondition
    {ell upper : A → ℤ} {b : V → ℤ} {n : A → ℤ}
    (h : BoundedTransshipment tail head ell upper b n) :
    HoffmanCutCondition tail head ell upper b := by
  classical
  intro S
  have hout :
      (∑ a ∈ outCut tail head S, n a) ≤
        ∑ a ∈ outCut tail head S, upper a := by
    exact Finset.sum_le_sum fun a _ => (h.1 a).2
  have hin :
      (∑ a ∈ inCut tail head S, ell a) ≤
        ∑ a ∈ inCut tail head S, n a := by
    exact Finset.sum_le_sum fun a _ => (h.1 a).1
  calc
    (∑ v ∈ S, b v) = ∑ v ∈ S, div tail head n v := by
      apply Finset.sum_congr rfl
      intro v _
      rw [h.2 v]
    _ = (∑ a ∈ outCut tail head S, n a) -
          ∑ a ∈ inCut tail head S, n a :=
      crossing_identity tail head n S
    _ ≤ (∑ a ∈ outCut tail head S, upper a) -
          ∑ a ∈ inCut tail head S, ell a :=
      sub_le_sub hout hin

/-- The sufficiency half of finite E02 as a proposition for a fixed finite
directed multigraph. `galeHoffmanSufficiency` below proves it. -/
def GaleHoffmanSufficiency : Prop :=
  ∀ (ell upper : A → ℤ) (b : V → ℤ),
    (∀ a, 0 ≤ ell a ∧ ell a ≤ upper a) →
    (∑ v, b v) = 0 →
    HoffmanCutCondition tail head ell upper b →
    ∃ n : A → ℤ, BoundedTransshipment tail head ell upper b n

/-- Unconditional finite-upper Gale--Hoffman sufficiency. -/
theorem galeHoffmanSufficiency : GaleHoffmanSufficiency tail head := by
  intro ell upper b hbounds hsum hcut
  obtain ⟨flow, hflowBounds, hflowDiv⟩ :=
    boundedTransshipment_of_cut tail head
      (fun a => (hbounds a).2) hsum hcut
  exact ⟨flow, hflowBounds, hflowDiv⟩

/-- Exact finite-upper E02 equivalence. -/
theorem boundedTransshipment_iff_cutCondition
    {ell upper : A → ℤ} {b : V → ℤ}
    (hbounds : ∀ a, 0 ≤ ell a ∧ ell a ≤ upper a)
    (hsum : (∑ v, b v) = 0) :
    (∃ flow : A → ℤ,
      BoundedTransshipment tail head ell upper b flow) ↔
        HoffmanCutCondition tail head ell upper b := by
  constructor
  · rintro ⟨flow, hflow⟩
    exact boundedTransshipment_implies_cutCondition tail head hflow
  · exact galeHoffmanSufficiency tail head ell upper b hbounds hsum

/-- Divergence vector for an integral s-t flow of value `r`. -/
def stBalance (s t : V) (r : ℤ) (v : V) : ℤ :=
  if v = s then r else if v = t then -r else 0

omit [Fintype V] in
/-- Sum of the s-t balance over a vertex subset. This helper makes the
four terminal-placement cases in the cut reduction explicit. -/
theorem sum_stBalance (s t : V) (r : ℤ) (S : Finset V) (hst : s ≠ t) :
    (∑ v ∈ S, stBalance s t r v) =
      (if s ∈ S then r else 0) + (if t ∈ S then -r else 0) := by
  classical
  calc
    (∑ v ∈ S, stBalance s t r v) =
        ∑ v ∈ S, ((if v = s then r else 0) +
          (if v = t then -r else 0)) := by
      apply Finset.sum_congr rfl
      intro v _
      unfold stBalance
      by_cases hvs : v = s
      · subst v
        simp [hst]
      · by_cases hvt : v = t
        · subst v
          simp [hvs]
        · simp [hvs, hvt]
    _ = (if s ∈ S then r else 0) + (if t ∈ S then -r else 0) := by
      rw [Finset.sum_add_distrib]
      rw [Finset.sum_ite_eq', Finset.sum_ite_eq']

/-- Exact cut decision condition in E01. -/
def STCutCondition (s t : V) (r : ℤ) (capacity : A → ℤ) : Prop :=
  ∀ S : Finset V, s ∈ S → t ∉ S →
    r ≤ ∑ a ∈ outCut tail head S, capacity a

/-- An integer s-t flow in the exact divergence/bounds form used by TP. -/
def IntegralSTFlow (s t : V) (r : ℤ) (capacity flow : A → ℤ) : Prop :=
  BoundedTransshipment tail head (fun _ => 0) capacity
    (stBalance s t r) flow

omit [Fintype V] in
/-- Necessity in E01. This is proved directly through E02 necessity. -/
theorem stCutCondition_of_flow
    {s t : V} {r : ℤ} {capacity flow : A → ℤ}
    (hst : s ≠ t)
    (hflow : IntegralSTFlow tail head s t r capacity flow) :
    STCutCondition tail head s t r capacity := by
  classical
  have hcut := boundedTransshipment_implies_cutCondition tail head hflow
  intro S hs ht
  have h := hcut S
  rw [sum_stBalance s t r S hst] at h
  simp [hs, ht] at h
  exact h

omit [Fintype V] in
/-- The E02 cut condition for an s-t balance follows from the ordinary
s-t cuts. This is the exact logical reduction behind max-flow sufficiency. -/
theorem hoffmanCutCondition_of_stCutCondition
    {s t : V} {r : ℤ} {capacity : A → ℤ}
    (hst : s ≠ t) (hr : 0 ≤ r) (hcap : ∀ a, 0 ≤ capacity a)
    (hcut : STCutCondition tail head s t r capacity) :
    HoffmanCutCondition tail head (fun _ => 0) capacity
      (stBalance s t r) := by
  classical
  intro S
  have hnonneg : 0 ≤ ∑ a ∈ outCut tail head S, capacity a :=
    Finset.sum_nonneg fun a _ => hcap a
  simp only [Finset.sum_const_zero, sub_zero]
  rw [sum_stBalance s t r S hst]
  by_cases hs : s ∈ S
  · by_cases ht : t ∈ S
    · simpa [hs, ht] using hnonneg
    · simpa [hs, ht] using hcut S hs ht
  · by_cases ht : t ∈ S
    · have hneg : -r ≤ ∑ a ∈ outCut tail head S, capacity a := by
        linarith
      simpa [hs, ht] using hneg
    · simpa [hs, ht] using hnonneg

omit [Fintype V] in
/-- The two endpoint-balance notations agree when the terminals are
distinct. -/
theorem endpointBalance_eq_stBalance
    {s t : V} (hst : s ≠ t) (r : ℤ) (v : V) :
    endpointBalance s t r v = stBalance s t r v := by
  unfold endpointBalance stBalance
  by_cases hvs : v = s
  · subst v
    simp [hst]
  · by_cases hvt : v = t
    · subst v
      simp [hvs]
    · simp [hvs, hvt]

/-- Unconditional integral max-flow sufficiency.  The proof in
`Shared.IntegralMaxFlow` chooses a maximum member of the finite capacity
box, augments along a simple residual chain when possible, and otherwise
extracts a saturated residual-reachability cut. -/
theorem stFlow_of_cut
    {s t : V} {r : ℤ} {capacity : A → ℤ}
    (hst : s ≠ t) (hr : 0 ≤ r) (hcap : ∀ a, 0 ≤ capacity a)
    (hcut : STCutCondition tail head s t r capacity) :
    ∃ flow : A → ℤ, IntegralSTFlow tail head s t r capacity flow := by
  classical
  obtain ⟨flow, hbound, hdiv⟩ :=
    integralSTFlow_of_cut tail head hst hr hcap hcut
  refine ⟨flow, hbound, ?_⟩
  intro v
  rw [hdiv]
  exact endpointBalance_eq_stBalance hst r v

/-- **E01, exact decision form.** For distinct terminals, nonnegative
integer target and capacities, the cut inequalities are equivalent to an
integral flow of exactly that value. -/
theorem integralSTFlow_iff_cut
    {s t : V} {r : ℤ} {capacity : A → ℤ}
    (hst : s ≠ t) (hr : 0 ≤ r) (hcap : ∀ a, 0 ≤ capacity a) :
    (∃ flow : A → ℤ,
      IntegralSTFlow tail head s t r capacity flow) ↔
        STCutCondition tail head s t r capacity := by
  constructor
  · rintro ⟨flow, hflow⟩
    exact stCutCondition_of_flow tail head hst hflow
  · exact stFlow_of_cut tail head hst hr hcap

/-- E01 sufficiency derived from an *explicit* E02 sufficiency hypothesis.
This remains useful as a dependency reduction, but E01 no longer depends
on it: `stFlow_of_cut` is unconditional. -/
theorem stFlow_of_galeHoffman
    {s t : V} {r : ℤ} {capacity : A → ℤ}
    (hGH : GaleHoffmanSufficiency tail head)
    (hst : s ≠ t) (hr : 0 ≤ r) (hcap : ∀ a, 0 ≤ capacity a)
    (hcut : STCutCondition tail head s t r capacity) :
    ∃ flow : A → ℤ, IntegralSTFlow tail head s t r capacity flow := by
  apply hGH (fun _ => 0) capacity (stBalance s t r)
  · intro a
    exact ⟨le_rfl, hcap a⟩
  · classical
    simpa using sum_stBalance s t r Finset.univ hst
  · exact hoffmanCutCondition_of_stCutCondition tail head hst hr hcap hcut

end NetworkFlows

section ErrorPredicates

variable {A : Type*}

def UpperError (x y : A → ℝ) (dmax : ℝ) : Prop :=
  ∀ a, y a ≤ x a + dmax

def StrictUpperError (x y : A → ℝ) (dmax : ℝ) : Prop :=
  ∀ a, y a < x a + dmax

def LowerError (x y : A → ℝ) (dmax : ℝ) : Prop :=
  ∀ a, x a - dmax ≤ y a

def StrictLowerError (x y : A → ℝ) (dmax : ℝ) : Prop :=
  ∀ a, x a - dmax < y a

def TwoSidedError (x y : A → ℝ) (dmax : ℝ) : Prop :=
  LowerError x y dmax ∧ UpperError x y dmax

def StrictTwoSidedError (x y : A → ℝ) (dmax : ℝ) : Prop :=
  StrictLowerError x y dmax ∧ StrictUpperError x y dmax

def FactorTwoError (x y : A → ℝ) (dmax : ℝ) : Prop :=
  ∀ a, x a / 2 - dmax ≤ y a ∧ y a ≤ 2 * x a + dmax

def CostNoMore (cost x y : A → ℝ) [Fintype A] : Prop :=
  (∑ a, cost a * y a) ≤ ∑ a, cost a * x a

def CapacityViolation (capacity load : A → ℝ) (error : ℝ) : Prop :=
  ∀ a, load a ≤ capacity a + error

end ErrorPredicates

section MS4Interface

/-- Divisibility over the reals in the Morell--Skutella sense. -/
def RealDivides (a b : ℝ) : Prop :=
  ∃ z : ℤ, b = (z : ℝ) * a

/-- Positive demands indexed from largest to smallest, with every later
demand dividing every earlier one. This is equivalent to the consecutive
chain in MS4. -/
def PositiveDivisibilityChain {k : ℕ} (d : Fin (k + 1) → ℝ) : Prop :=
  (∀ i, 0 < d i) ∧
    ∀ i j, i ≤ j → RealDivides (d j) (d i)

variable {k : ℕ} {A : Type*} [Fintype A]
variable (Route : Fin (k + 1) → Type*)
variable [∀ i, Fintype (Route i)]
variable (uses : ∀ i, Route i → A → Bool)

def FractionalRouteWeights (weight : ∀ i, Route i → ℝ) : Prop :=
  (∀ i p, 0 ≤ weight i p) ∧
    ∀ i, ∑ p, weight i p = 1

def fractionalPathLoad (d : Fin (k + 1) → ℝ)
    (weight : ∀ i, Route i → ℝ) (a : A) : ℝ :=
  ∑ i, d i * ∑ p, weight i p * if uses i p a then 1 else 0

def integralPathLoad (d : Fin (k + 1) → ℝ)
    (choice : ∀ i, Route i) (a : A) : ℝ :=
  ∑ i, d i * if uses i (choice i) a then 1 else 0

/-- The exact load/convex-combination conclusion of E03 for a supplied
finite route system. This interface does not encode the hypothesis that
`Route` and `uses` arise from paths in one single-source DAG, so it is not
the universal graph theorem. It is a proposition, not a proof or axiom. -/
def MorellSkutella4 (d : Fin (k + 1) → ℝ)
    (weight : ∀ i, Route i → ℝ) : Prop :=
  PositiveDivisibilityChain d →
  FractionalRouteWeights Route weight →
  ∃ coeff : ((i : Fin (k + 1)) → Route i) → ℝ,
    (∀ choice, 0 ≤ coeff choice) ∧
    (∑ choice, coeff choice) = 1 ∧
    (∀ a,
      (∑ choice, coeff choice * integralPathLoad Route uses d choice a) =
        fractionalPathLoad Route uses d weight a) ∧
    (∀ choice, 0 < coeff choice →
      ∀ a, |integralPathLoad Route uses d choice a -
        fractionalPathLoad Route uses d weight a| ≤ d 0)

end MS4Interface

section LiuReisInterface

def FractionalAssignment (m n : ℕ) (x : ℕ → ℕ → ℝ) : Prop :=
  (∀ i < m, ∀ j < n, 0 ≤ x i j ∧ x i j ≤ 1) ∧
    ∀ j < n, ∑ i ∈ Finset.range m, x i j = 1

def IntegralAssignment (m n : ℕ) (y : ℕ → ℕ → ℝ) : Prop :=
  (∀ i < m, ∀ j < n, y i j = 0 ∨ y i j = 1) ∧
    ∀ j < n, ∑ i ∈ Finset.range m, y i j = 1

def IsMaximumOn (n : ℕ) (d : ℕ → ℝ) (dmax : ℝ) : Prop :=
  (∀ j < n, d j ≤ dmax) ∧ ∃ j < n, d j = dmax

/-- Exact finite existential conclusion of Liu--Reis Theorem 1 (E10).
The linear-time claim is not encoded. Defining this proposition does not
prove it. -/
def LiuReisStatement (m n : ℕ) (x : ℕ → ℕ → ℝ)
    (d : ℕ → ℝ) (dmax : ℝ) : Prop :=
  1 < m →
  0 < n →
  FractionalAssignment m n x →
  (∀ j < n, 0 < d j) →
  IsMaximumOn n d dmax →
  ∃ y : ℕ → ℕ → ℝ,
    IntegralAssignment m n y ∧
    ∀ i < m, ∀ t ≤ n,
      |∑ j ∈ Finset.range t, d j * (x i j - y i j)| ≤
        (1 - 1 / (2 * (m : ℝ) - 2)) * dmax

end LiuReisInterface

end Msverify.ExternalInputs

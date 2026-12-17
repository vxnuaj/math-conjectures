/-
# General.lean — Stage 2 / B01--B08

This module formalizes the general bottom-up rounding chain and the
residual-riding construction. The graph input to Theorem 4 is explicit
here and is discharged in Aggregate.lean.
-/
import Msverify.Foundations
import Msverify.ExternalInputs.ExternalInputs

namespace Msverify.EstablishedBounds

open Msverify.ExternalInputs

/-- Bottom-up floor rounding of a nonempty demand vector indexed from
largest to smallest. -/
noncomputable def bottomUpRounded :
    {n : ℕ} → (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ
  | 0, demand => demand
  | n + 1, demand =>
      let tailDemand : Fin (n + 1) → ℝ := fun i => demand i.succ
      let tailRounded := bottomUpRounded tailDemand
      Fin.cases
        ((⌊demand 0 / tailRounded 0⌋ : ℝ) * tailRounded 0)
        tailRounded

/-- Exact recurrence defining the bottom-up floor chain. -/
def IsBottomUpFloorChain {n : ℕ}
    (demand rounded : Fin (n + 1) → ℝ) : Prop :=
  rounded (Fin.last n) = demand (Fin.last n) ∧
    ∀ i : Fin n,
      rounded i.castSucc =
        (⌊demand i.castSucc / rounded i.succ⌋ : ℝ) *
          rounded i.succ

@[simp] theorem bottomUpRounded_one
    (demand : Fin 1 → ℝ) :
    bottomUpRounded demand = demand := rfl

@[simp] theorem bottomUpRounded_succ_zero
    {n : ℕ} (demand : Fin (n + 2) → ℝ) :
    bottomUpRounded demand 0 =
      (⌊demand 0 /
          bottomUpRounded (fun i : Fin (n + 1) => demand i.succ) 0⌋ : ℝ) *
        bottomUpRounded (fun i : Fin (n + 1) => demand i.succ) 0 := by
  rfl

@[simp] theorem bottomUpRounded_succ
    {n : ℕ} (demand : Fin (n + 2) → ℝ) (i : Fin (n + 1)) :
    bottomUpRounded demand i.succ =
      bottomUpRounded (fun j : Fin (n + 1) => demand j.succ) i := by
  rfl

/-- The recursive function satisfies the displayed bottom-up recurrence. -/
theorem bottomUpRounded_is_chain
    {n : ℕ} (demand : Fin (n + 1) → ℝ) :
    IsBottomUpFloorChain demand (bottomUpRounded demand) := by
  induction n with
  | zero =>
      constructor
      · rfl
      · intro i
        exact Fin.elim0 i
  | succ n ih =>
      let tailDemand : Fin (n + 1) → ℝ := fun i => demand i.succ
      have htail := ih tailDemand
      constructor
      ·
        calc
          bottomUpRounded demand (Fin.last (n + 1)) =
              bottomUpRounded tailDemand (Fin.last n) := by
                rw [show Fin.last (n + 1) = (Fin.last n).succ by ext; simp]
                exact bottomUpRounded_succ demand (Fin.last n)
          _ = demand (Fin.last (n + 1)) := by
                simpa [tailDemand] using htail.1
      · intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · rfl
        · simpa [tailDemand] using htail.2 j

/-- The exact real floor-rounding inequalities used at every level. -/
theorem floorRound_facts (d base : ℝ)
    (hbase : 0 < base) (hle : base ≤ d) :
    0 < (⌊d / base⌋ : ℝ) * base ∧
      base ≤ (⌊d / base⌋ : ℝ) * base ∧
      (⌊d / base⌋ : ℝ) * base ≤ d ∧
      0 ≤ d - (⌊d / base⌋ : ℝ) * base ∧
      d - (⌊d / base⌋ : ℝ) * base < base := by
  have hq1z : (1 : ℤ) ≤ ⌊d / base⌋ := by
    rw [Int.le_floor]
    norm_num
    exact (le_div_iff₀ hbase).2 (by simpa using hle)
  have hq1 : (1 : ℝ) ≤ (⌊d / base⌋ : ℝ) := by
    exact_mod_cast hq1z
  have hfloor : (⌊d / base⌋ : ℝ) ≤ d / base :=
    Int.floor_le _
  have hfloor' : d / base < (⌊d / base⌋ : ℝ) + 1 :=
    Int.lt_floor_add_one _
  have hround_le :
      (⌊d / base⌋ : ℝ) * base ≤ d := by
    calc
      (⌊d / base⌋ : ℝ) * base ≤ (d / base) * base :=
        mul_le_mul_of_nonneg_right hfloor (le_of_lt hbase)
      _ = d := by field_simp
  have hres :
      d - (⌊d / base⌋ : ℝ) * base < base := by
    have := mul_lt_mul_of_pos_right hfloor' hbase
    rw [div_mul_cancel₀ d (ne_of_gt hbase)] at this
    linarith
  constructor
  · positivity
  constructor
  · nlinarith
  constructor
  · exact hround_le
  constructor
  · linarith
  · exact hres

/-- Morell--Skutella real divisibility is reflexive. -/
theorem realDivides_refl (a : ℝ) : RealDivides a a :=
  ⟨1, by simp⟩

/-- Morell--Skutella real divisibility is transitive. -/
theorem realDivides_trans {a b c : ℝ}
    (hab : RealDivides a b) (hbc : RealDivides b c) :
    RealDivides a c := by
  obtain ⟨m, rfl⟩ := hab
  obtain ⟨n, rfl⟩ := hbc
  refine ⟨n * m, ?_⟩
  push_cast
  ring

/-- Consecutive divisibility on a finite linear order implies the all-pairs
form used by the exact E03 interface. -/
theorem realDivides_all_of_adjacent {n : ℕ}
    (rounded : Fin (n + 1) → ℝ)
    (hadj : ∀ i : Fin n,
      RealDivides (rounded i.succ) (rounded i.castSucc)) :
    ∀ i j, i ≤ j → RealDivides (rounded j) (rounded i) := by
  intro i j hij
  revert i
  induction j using Fin.induction with
  | zero =>
      intro i hij
      have hi : i = 0 := by
        apply Fin.ext
        have hval := (Fin.le_iff_val_le_val).1 hij
        simp only [Fin.val_zero] at hval ⊢
        omega
      subst i
      exact realDivides_refl _
  | @succ j ih =>
      intro i hij
      by_cases hieq : i = j.succ
      · subst i
        exact realDivides_refl _
      · have hilt : i < j.succ := lt_of_le_of_ne hij hieq
        have hiold : i ≤ j.castSucc := by
          apply (Fin.le_iff_val_le_val).2
          exact Nat.le_of_lt_succ hilt
        exact realDivides_trans (hadj j) (ih i hiold)

/-- B01, exact general finite form.  Sorted positive demands and the
bottom-up recurrence give a positive nonincreasing divisibility chain,
downward rounding, and the strict residual bound at every adjacent pair. -/
theorem floorChain_properties {n : ℕ}
    (demand rounded : Fin (n + 1) → ℝ)
    (hpositive : ∀ i, 0 < demand i)
    (hsorted : Antitone demand)
    (hchain : IsBottomUpFloorChain demand rounded) :
    (∀ i, 0 < rounded i ∧ rounded i ≤ demand i) ∧
    Antitone rounded ∧
    PositiveDivisibilityChain rounded ∧
    (∀ i : Fin n,
      0 ≤ demand i.castSucc - rounded i.castSucc ∧
      demand i.castSucc - rounded i.castSucc < rounded i.succ ∧
      rounded i.succ ≤ demand i.succ) := by
  have hpoint :
      ∀ i, 0 < rounded i ∧ rounded i ≤ demand i := by
    intro i
    induction i using Fin.reverseInduction with
    | last =>
        rw [hchain.1]
        exact ⟨hpositive _, le_rfl⟩
    | cast i ih =>
        rw [hchain.2 i]
        have hnext_order : demand i.succ ≤ demand i.castSucc :=
          hsorted (Fin.castSucc_le_succ i)
        have hfacts :=
          floorRound_facts (demand i.castSucc) (rounded i.succ)
            ih.1 (ih.2.trans hnext_order)
        exact ⟨hfacts.1, hfacts.2.2.1⟩
  have hadj :
      ∀ i : Fin n,
        RealDivides (rounded i.succ) (rounded i.castSucc) := by
    intro i
    refine ⟨⌊demand i.castSucc / rounded i.succ⌋, ?_⟩
    exact hchain.2 i
  have hanti : Antitone rounded := by
    rw [Fin.antitone_iff_succ_le]
    intro i
    rw [hchain.2 i]
    exact (floorRound_facts (demand i.castSucc) (rounded i.succ)
      (hpoint i.succ).1
      ((hpoint i.succ).2.trans
        (hsorted (Fin.castSucc_le_succ i)))).2.1
  refine ⟨hpoint, hanti, ?_, ?_⟩
  · exact ⟨fun i => (hpoint i).1,
      realDivides_all_of_adjacent rounded hadj⟩
  · intro i
    have hfacts :=
      floorRound_facts (demand i.castSucc) (rounded i.succ)
        (hpoint i.succ).1
        ((hpoint i.succ).2.trans
          (hsorted (Fin.castSucc_le_succ i)))
    rw [hchain.2 i]
    exact ⟨hfacts.2.2.2.1, hfacts.2.2.2.2, (hpoint i.succ).2⟩

/-- The recursively defined chain has all B01 properties. -/
theorem bottomUpRounded_properties {n : ℕ}
    (demand : Fin (n + 1) → ℝ)
    (hpositive : ∀ i, 0 < demand i)
    (hsorted : Antitone demand) :
    (∀ i, 0 < bottomUpRounded demand i ∧
      bottomUpRounded demand i ≤ demand i) ∧
    Antitone (bottomUpRounded demand) ∧
    PositiveDivisibilityChain (bottomUpRounded demand) ∧
    (∀ i : Fin n,
      0 ≤ demand i.castSucc - bottomUpRounded demand i.castSucc ∧
      demand i.castSucc - bottomUpRounded demand i.castSucc <
        bottomUpRounded demand i.succ ∧
      bottomUpRounded demand i.succ ≤ demand i.succ) :=
  floorChain_properties demand (bottomUpRounded demand)
    hpositive hsorted (bottomUpRounded_is_chain demand)

section ResidualRiding

variable {k : ℕ} {A : Type*} [Fintype A]
variable (Route : Fin (k + 1) → Type*)
variable [∀ i, Fintype (Route i)]
variable (uses : ∀ i, Route i → A → Bool)

/-- Probability that the fractional route mixture of commodity `i` uses
coordinate `a`. -/
def routePresence (weight : ∀ i, Route i → ℝ)
    (i : Fin (k + 1)) (a : A) : ℝ :=
  ∑ p, weight i p * if uses i p a then 1 else 0

theorem routePresence_nonneg
    {weight : ∀ i, Route i → ℝ}
    (hweight : FractionalRouteWeights Route weight)
    (i : Fin (k + 1)) (a : A) :
    0 ≤ routePresence Route uses weight i a := by
  unfold routePresence
  apply Finset.sum_nonneg
  intro p _
  by_cases h : uses i p a = true
  · simp [h, hweight.1 i p]
  · simp [h]

theorem routePresence_le_one
    {weight : ∀ i, Route i → ℝ}
    (hweight : FractionalRouteWeights Route weight)
    (i : Fin (k + 1)) (a : A) :
    routePresence Route uses weight i a ≤ 1 := by
  calc
    routePresence Route uses weight i a ≤ ∑ p, weight i p := by
      unfold routePresence
      apply Finset.sum_le_sum
      intro p _
      by_cases h : uses i p a = true
      · simp [h]
      · simp [h, hweight.1 i p]
    _ = 1 := hweight.2 i

theorem routeResidual_abs_le
    {weight : ∀ i, Route i → ℝ}
    (hweight : FractionalRouteWeights Route weight)
    (choice : ∀ i, Route i)
    {residual : Fin (k + 1) → ℝ}
    (hresidual : ∀ i, 0 ≤ residual i)
    (i : Fin (k + 1)) (a : A) :
    |residual i *
        ((if uses i (choice i) a then 1 else 0) -
          routePresence Route uses weight i a)| ≤ residual i := by
  have hp0 := routePresence_nonneg Route uses hweight i a
  have hp1 := routePresence_le_one Route uses hweight i a
  by_cases huses : uses i (choice i) a = true
  · rw [if_pos huses, abs_mul, abs_of_nonneg (hresidual i),
      abs_of_nonneg (sub_nonneg.mpr hp1)]
    nlinarith [hresidual i]
  · rw [if_neg huses, zero_sub, abs_mul,
      abs_of_nonneg (hresidual i), abs_neg, abs_of_nonneg hp0]
    nlinarith [hresidual i]

/-- B02's exact finite-sum algebra, before invoking MS4.  The rounded
routing and the original routing use the same route choice. -/
theorem residualRiding_bound
    (demand rounded : Fin (k + 1) → ℝ)
    (weight : ∀ i, Route i → ℝ)
    (choice : ∀ i, Route i)
    (hweight : FractionalRouteWeights Route weight)
    (hrounded : ∀ i, rounded i ≤ demand i)
    (hMS : ∀ a,
      |integralPathLoad Route uses rounded choice a -
        fractionalPathLoad Route uses rounded weight a| ≤ rounded 0) :
    ∀ a,
      |integralPathLoad Route uses demand choice a -
        fractionalPathLoad Route uses demand weight a| ≤
          rounded 0 + ∑ i, (demand i - rounded i) := by
  intro a
  let residual : Fin (k + 1) → ℝ :=
    fun i => demand i - rounded i
  let indicator : (i : Fin (k + 1)) → Route i → ℝ :=
    fun i p => if uses i p a then 1 else 0
  let presence : Fin (k + 1) → ℝ :=
    fun i => routePresence Route uses weight i a
  have hresidual : ∀ i, 0 ≤ residual i :=
    fun i => sub_nonneg.mpr (hrounded i)
  have hidentity :
      integralPathLoad Route uses demand choice a -
          fractionalPathLoad Route uses demand weight a =
        (integralPathLoad Route uses rounded choice a -
          fractionalPathLoad Route uses rounded weight a) +
        ∑ i, residual i * (indicator i (choice i) - presence i) := by
    unfold integralPathLoad fractionalPathLoad
    simp only [presence, indicator, routePresence]
    rw [← Finset.sum_sub_distrib]
    calc
      (∑ i, (
          demand i * (if uses i (choice i) a then 1 else 0) -
            demand i *
              ∑ p, weight i p *
                (if uses i p a then 1 else 0))) =
          ∑ i,
            ((rounded i * (if uses i (choice i) a then 1 else 0) -
              rounded i *
                ∑ p, weight i p *
                  (if uses i p a then 1 else 0)) +
             residual i *
               ((if uses i (choice i) a then 1 else 0) -
                ∑ p, weight i p *
                  (if uses i p a then 1 else 0))) := by
            apply Finset.sum_congr rfl
            intro i _
            dsimp [residual]
            ring
      _ =
          (∑ i,
              (rounded i * (if uses i (choice i) a then 1 else 0) -
               rounded i *
                 ∑ p, weight i p *
                   (if uses i p a then 1 else 0))) +
          ∑ i, residual i *
            ((if uses i (choice i) a then 1 else 0) -
             ∑ p, weight i p *
               (if uses i p a then 1 else 0)) := by
            rw [Finset.sum_add_distrib]
      _ =
          ((∑ i, rounded i *
              (if uses i (choice i) a then 1 else 0)) -
           (∑ i, rounded i *
              ∑ p, weight i p *
                (if uses i p a then 1 else 0))) +
          ∑ i, residual i *
            ((if uses i (choice i) a then 1 else 0) -
             ∑ p, weight i p *
               (if uses i p a then 1 else 0)) := by
            rw [Finset.sum_sub_distrib]
  rw [hidentity]
  calc
    |(integralPathLoad Route uses rounded choice a -
        fractionalPathLoad Route uses rounded weight a) +
      ∑ i, residual i * (indicator i (choice i) - presence i)| ≤
        |integralPathLoad Route uses rounded choice a -
          fractionalPathLoad Route uses rounded weight a| +
        |∑ i, residual i * (indicator i (choice i) - presence i)| :=
      abs_add_le _ _
    _ ≤ rounded 0 +
        ∑ i, |residual i * (indicator i (choice i) - presence i)| := by
      exact add_le_add (hMS a)
        (Finset.abs_sum_le_sum_abs
          (fun i => residual i * (indicator i (choice i) - presence i))
          Finset.univ)
    _ ≤ rounded 0 + ∑ i, residual i := by
      apply add_le_add le_rfl
      apply Finset.sum_le_sum
      intro i _
      exact routeResidual_abs_le Route uses hweight choice hresidual i a

/-- B02, including the published MS4 boundary: every positive chain route
mixture has at least one same-route residual lift with the stated error.
`hE03` is an explicit theorem premise. -/
theorem residualRiding_of_ms4
    (demand rounded : Fin (k + 1) → ℝ)
    (weight : ∀ i, Route i → ℝ)
    (hweight : FractionalRouteWeights Route weight)
    (hrounded : ∀ i, rounded i ≤ demand i)
    (hchain : PositiveDivisibilityChain rounded)
    (hE03 : MorellSkutella4 Route uses rounded weight) :
    ∃ choice : ∀ i, Route i,
      ∀ a,
        |integralPathLoad Route uses demand choice a -
          fractionalPathLoad Route uses demand weight a| ≤
            rounded 0 + ∑ i, (demand i - rounded i) := by
  obtain ⟨coeff, hcoeff, hsum, _, hbox⟩ := hE03 hchain hweight
  have hsumpos : 0 < ∑ choice, coeff choice := by
    rw [hsum]
    norm_num
  obtain ⟨choice, _, hchoice⟩ :=
    (Finset.sum_pos_iff_of_nonneg
      (fun choice _ => hcoeff choice)).mp hsumpos
  refine ⟨choice, residualRiding_bound Route uses demand rounded weight
    choice hweight hrounded ?_⟩
  exact hbox choice hchoice

end ResidualRiding

section GraphResidualRiding

variable {k : ℕ} {V A : Type*} [Fintype V] [Fintype A]
variable [DecidableEq V] [DecidableEq A]
variable (tail head : A → V)

/-- The route type in the published graph theorem. -/
abbrev GraphRoute (s : V) (terminal : Fin (k + 1) → V)
    (i : Fin (k + 1)) :=
  DirectedPath tail head s (terminal i)

/-- Boolean arc incidence used to instantiate E03. -/
def graphUsesArc (s : V) (terminal : Fin (k + 1) → V)
    (i : Fin (k + 1))
    (p : GraphRoute tail head s terminal i) (a : A) : Bool :=
  decide (a ∈ p.arcs)

@[simp] theorem graphUsesArc_indicator
    (s : V) (terminal : Fin (k + 1) → V)
    (i : Fin (k + 1))
    (p : GraphRoute tail head s terminal i) (a : A) :
    (if graphUsesArc tail head s terminal i p a then (1 : ℝ) else 0) =
      (p.flow a : ℝ) := by
  by_cases ha : a ∈ p.arcs
  · have hp := p.flow_eq_one_iff_mem a
    have : p.flow a = 1 := hp.2 ha
    simp [graphUsesArc, ha, this]
  · have hp := p.flow_eq_zero_iff_not_mem a
    have : p.flow a = 0 := hp.2 ha
    simp [graphUsesArc, ha, this]

/-- Theorem 4 on the full path family of a finite DAG. -/
def PublishedMS4ForDAG
    (s : V) (terminal : Fin (k + 1) → V) : Prop :=
  IsRankedDAG tail head →
  ∀ (rounded : Fin (k + 1) → ℝ)
    (weight : ∀ i, GraphRoute tail head s terminal i → ℝ),
    MorellSkutella4
      (GraphRoute tail head s terminal)
      (graphUsesArc tail head s terminal)
      rounded weight

/-- The normalized weights supplied by a positive-demand path
decomposition are a probability distribution for every commodity. -/
theorem normalizedGraphWeights_are_fractional
    (s : V) (terminal : Fin (k + 1) → V)
    (demand : Fin (k + 1) → ℝ)
    (rawWeight : ∀ i, GraphRoute tail head s terminal i → ℝ)
    (hpositive : ∀ i, 0 < demand i)
    (hrawnonneg : ∀ i p, 0 ≤ rawWeight i p)
    (hrawsum : ∀ i, ∑ p, rawWeight i p = demand i) :
    FractionalRouteWeights
      (GraphRoute tail head s terminal)
      (fun i p => rawWeight i p / demand i) := by
  constructor
  · intro i p
    exact div_nonneg (hrawnonneg i p) (le_of_lt (hpositive i))
  · intro i
    rw [← Finset.sum_div, hrawsum i]
    exact div_self (ne_of_gt (hpositive i))

/-- Path-decomposition reconstruction agrees exactly with the normalized
fractional route load in E03. -/
theorem fractionalPathLoad_eq_commoditySum
    (s : V) (terminal : Fin (k + 1) → V)
    (demand : Fin (k + 1) → ℝ)
    (commodity : Fin (k + 1) → A → ℝ)
    (rawWeight : ∀ i, GraphRoute tail head s terminal i → ℝ)
    (hpositive : ∀ i, 0 < demand i)
    (hreconstruct : ∀ i a,
      commodity i a =
        ∑ p, rawWeight i p * ((p.flow a : ℤ) : ℝ)) :
    ∀ a,
      fractionalPathLoad
          (GraphRoute tail head s terminal)
          (graphUsesArc tail head s terminal)
          demand (fun i p => rawWeight i p / demand i) a =
        ∑ i, commodity i a := by
  intro a
  unfold fractionalPathLoad
  apply Finset.sum_congr rfl
  intro i _
  rw [hreconstruct i a]
  simp_rw [graphUsesArc_indicator]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  field_simp [ne_of_gt (hpositive i)]

/-- E03's integral route load is the shared graph routing load. -/
theorem integralPathLoad_eq_routingLoad
    (s : V) (terminal : Fin (k + 1) → V)
    (demand : Fin (k + 1) → ℝ)
    (route : Routing tail head s terminal) :
    ∀ a,
      integralPathLoad
          (GraphRoute tail head s terminal)
          (graphUsesArc tail head s terminal)
          demand route a =
        routingLoad tail head demand route a := by
  intro a
  unfold integralPathLoad routingLoad
  apply Finset.sum_congr rfl
  intro i _
  rw [graphUsesArc_indicator]

/-- B02 in its full graph-level form, with explicit path-decomposition and
published-MS4 premises.  The conclusion is an actual routing on the input
graph and compares it with the original aggregate commodity flow. -/
theorem graphResidualRiding
    (s : V) (terminal : Fin (k + 1) → V)
    (demand rounded : Fin (k + 1) → ℝ)
    (commodity : Fin (k + 1) → A → ℝ)
    (hdag : IsRankedDAG tail head)
    (hpositive : ∀ i, 0 < demand i)
    (hdec : ∀ i,
      PathDecomposition tail head s (terminal i)
        (demand i) (commodity i))
    (hrounded : ∀ i, rounded i ≤ demand i)
    (hchain : PositiveDivisibilityChain rounded)
    (hE03 : PublishedMS4ForDAG tail head s terminal) :
    ∃ route : Routing tail head s terminal,
      ∀ a,
        |routingLoad tail head demand route a -
          ∑ i, commodity i a| ≤
            rounded 0 + ∑ i, (demand i - rounded i) := by
  classical
  let rawWeight :
      ∀ i, GraphRoute tail head s terminal i → ℝ :=
    fun i => Classical.choose (hdec i)
  have hraw :
      ∀ i,
        (∀ p, 0 ≤ rawWeight i p) ∧
        (∑ p, rawWeight i p = demand i) ∧
        ∀ a, commodity i a =
          ∑ p, rawWeight i p * (p.flow a : ℝ) := by
    intro i
    exact Classical.choose_spec (hdec i)
  let weight :
      ∀ i, GraphRoute tail head s terminal i → ℝ :=
    fun i p => rawWeight i p / demand i
  have hweight :
      FractionalRouteWeights
        (GraphRoute tail head s terminal) weight := by
    exact normalizedGraphWeights_are_fractional tail head s terminal
      demand rawWeight hpositive (fun i p => (hraw i).1 p)
      (fun i => (hraw i).2.1)
  have hfrac :
      ∀ a,
        fractionalPathLoad
            (GraphRoute tail head s terminal)
            (graphUsesArc tail head s terminal)
            demand weight a =
          ∑ i, commodity i a := by
    exact fractionalPathLoad_eq_commoditySum tail head s terminal
      demand commodity rawWeight hpositive (fun i => (hraw i).2.2)
  obtain ⟨route, hroute⟩ :=
    residualRiding_of_ms4
      (GraphRoute tail head s terminal)
      (graphUsesArc tail head s terminal)
      demand rounded weight hweight hrounded hchain
      (hE03 hdag rounded weight)
  refine ⟨route, ?_⟩
  intro a
  simpa [integralPathLoad_eq_routingLoad tail head s terminal
      demand route a, hfrac a] using hroute a

end GraphResidualRiding

section GlobalBounds

variable {V A : Type*} [Fintype V] [Fintype A]
variable [DecidableEq V] [DecidableEq A]
variable (tail head : A → V)

/-- Exact existential two-sided routing predicate used by B03--B08. -/
def HasRoutingWithin {m : ℕ}
    (s : V) (terminal : Fin m → V)
    (demand : Fin m → ℝ) (commodity : Fin m → A → ℝ)
    (error : ℝ) : Prop :=
  ∃ route : Routing tail head s terminal,
    ∀ a,
      |routingLoad tail head demand route a -
        ∑ i, commodity i a| ≤ error

/-- Strict counterpart used by Corollary D's literal `< dmax + dmin`
statement. -/
def HasRoutingStrictlyWithin {m : ℕ}
    (s : V) (terminal : Fin m → V)
    (demand : Fin m → ℝ) (commodity : Fin m → A → ℝ)
    (error : ℝ) : Prop :=
  ∃ route : Routing tail head s terminal,
    ∀ a,
      |routingLoad tail head demand route a -
        ∑ i, commodity i a| < error

/-- The one-commodity base case used in B17. -/
theorem conjectureOne_k1
    (s : V) (terminal : Fin 1 → V)
    (demand : Fin 1 → ℝ) (commodity : Fin 1 → A → ℝ)
    (hpositive : ∀ i, 0 < demand i)
    (hdec : ∀ i,
      PathDecomposition tail head s (terminal i)
        (demand i) (commodity i)) :
    HasRoutingWithin tail head s terminal demand commodity (demand 0) := by
  obtain ⟨weight, hweight, hsum, _⟩ := hdec 0
  have hsumpos : 0 < ∑ p, weight p := by
    rw [hsum]
    exact hpositive 0
  obtain ⟨p, _, _hp⟩ :=
    (Finset.sum_pos_iff_of_nonneg
      (fun p _ => hweight p)).mp hsumpos
  let route : Routing tail head s terminal :=
    fun i => by
      have hi : i = 0 := Fin.eq_zero i
      subst i
      exact p
  refine ⟨route, ?_⟩
  intro a
  have hx0 : 0 ≤ commodity 0 a :=
    PathDecomposition.flow_nonneg
      (tail := tail) (head := head) (hdec 0) a
  have hxd : commodity 0 a ≤ demand 0 :=
    PathDecomposition.flow_le_value
      (tail := tail) (head := head) (hdec 0) a
  have hload :
      routingLoad tail head demand route a =
        demand 0 * (p.flow a : ℝ) := by
    unfold routingLoad
    rw [Fin.sum_univ_one]
  rw [hload, Fin.sum_univ_one]
  rcases p.flow_eq_zero_or_one a with hp0 | hp1
  · rw [hp0]
    norm_num
    rw [abs_of_nonneg hx0]
    exact hxd
  · rw [hp1]
    norm_num
    rw [abs_le]
    constructor <;> linarith

/-- B03 / Theorem A: Conjecture 1 for exactly two commodities, conditional
only on the explicitly supplied published E03 theorem. -/
theorem conjectureOne_k2
    (s : V) (terminal : Fin 2 → V)
    (demand : Fin 2 → ℝ) (commodity : Fin 2 → A → ℝ)
    (hdag : IsRankedDAG tail head)
    (hpositive : ∀ i, 0 < demand i)
    (hsorted : Antitone demand)
    (hdec : ∀ i,
      PathDecomposition tail head s (terminal i)
        (demand i) (commodity i))
    (hE03 : PublishedMS4ForDAG tail head s terminal) :
    HasRoutingWithin tail head s terminal demand commodity (demand 0) := by
  let rounded := bottomUpRounded demand
  have hprops :=
    bottomUpRounded_properties demand hpositive hsorted
  obtain ⟨route, hroute⟩ :=
    graphResidualRiding tail head s terminal demand rounded commodity
      hdag hpositive hdec (fun i => (hprops.1 i).2)
      hprops.2.2.1 hE03
  refine ⟨route, ?_⟩
  intro a
  have heq :
      rounded 0 + ∑ i, (demand i - rounded i) = demand 0 := by
    rw [Fin.sum_univ_two]
    change
      rounded 0 +
        ((demand 0 - rounded 0) + (demand 1 - rounded 1)) =
          demand 0
    have hlast := (bottomUpRounded_is_chain demand).1
    have hlastIndex : (Fin.last 1 : Fin 2) = 1 := by decide
    rw [hlastIndex] at hlast
    have hlast' : rounded 1 = demand 1 := by
      simpa [rounded] using hlast
    rw [hlast']
    ring
  rw [← heq]
  exact hroute a

/-- Round only the largest demand down to an integer multiple of the
second largest demand. -/
noncomputable def roundOnlyHead {n : ℕ}
    (demand : Fin (n + 2) → ℝ) : Fin (n + 2) → ℝ :=
  Fin.cases
    ((⌊demand 0 / demand 1⌋ : ℝ) * demand 1)
    (fun i => demand i.succ)

@[simp] theorem roundOnlyHead_zero {n : ℕ}
    (demand : Fin (n + 2) → ℝ) :
    roundOnlyHead demand 0 =
      (⌊demand 0 / demand 1⌋ : ℝ) * demand 1 := rfl

@[simp] theorem roundOnlyHead_succ {n : ℕ}
    (demand : Fin (n + 2) → ℝ) (i : Fin (n + 1)) :
    roundOnlyHead demand i.succ = demand i.succ := rfl

/-- The head-only construction extends a divisibility chain on all smaller
demands to a chain on all demands. -/
theorem roundOnlyHead_properties {n : ℕ}
    (demand : Fin (n + 2) → ℝ)
    (hpositive : ∀ i, 0 < demand i)
    (hsorted : Antitone demand)
    (htail : PositiveDivisibilityChain
      (fun i : Fin (n + 1) => demand i.succ)) :
    (∀ i, 0 < roundOnlyHead demand i ∧
      roundOnlyHead demand i ≤ demand i) ∧
    PositiveDivisibilityChain (roundOnlyHead demand) := by
  have hfloor :=
    floorRound_facts (demand 0) (demand 1)
      (hpositive 1) (hsorted (Fin.zero_le 1))
  have hpoint :
      ∀ i, 0 < roundOnlyHead demand i ∧
        roundOnlyHead demand i ≤ demand i := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact ⟨hfloor.1, hfloor.2.2.1⟩
    · simp [hpositive j.succ]
  refine ⟨hpoint, ⟨fun i => (hpoint i).1, ?_⟩⟩
  apply realDivides_all_of_adjacent
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact ⟨⌊demand 0 / demand 1⌋, rfl⟩
  ·
    have hdiv :=
      htail.2 j.castSucc j.succ (Fin.castSucc_le_succ j)
    simpa using hdiv

/-- B04 / Theorem B: a divisibility chain on every demand except the
largest already gives the conjectured `dmax` error. -/
theorem conjectureOne_of_chainTail {n : ℕ}
    (s : V) (terminal : Fin (n + 2) → V)
    (demand : Fin (n + 2) → ℝ)
    (commodity : Fin (n + 2) → A → ℝ)
    (hdag : IsRankedDAG tail head)
    (hpositive : ∀ i, 0 < demand i)
    (hsorted : Antitone demand)
    (hdec : ∀ i,
      PathDecomposition tail head s (terminal i)
        (demand i) (commodity i))
    (htail : PositiveDivisibilityChain
      (fun i : Fin (n + 1) => demand i.succ))
    (hE03 : PublishedMS4ForDAG tail head s terminal) :
    HasRoutingWithin tail head s terminal demand commodity (demand 0) := by
  let rounded := roundOnlyHead demand
  have hprops :=
    roundOnlyHead_properties demand hpositive hsorted htail
  obtain ⟨route, hroute⟩ :=
    graphResidualRiding tail head s terminal demand rounded commodity
      hdag hpositive hdec (fun i => (hprops.1 i).2)
      hprops.2 hE03
  refine ⟨route, ?_⟩
  intro a
  have heq :
      rounded 0 + ∑ i, (demand i - rounded i) = demand 0 := by
    rw [Fin.sum_univ_succ]
    have htailzero :
        (∑ i : Fin (n + 1),
          (demand i.succ - rounded i.succ)) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      simp [rounded, roundOnlyHead]
    rw [htailzero]
    ring
  rw [← heq]
  exact hroute a

/-- B05 / Lemma R, exact contrapositive form.  A genuine three-commodity
counterexample cannot have `d₃ ∣ d₂`. -/
theorem openRegime_not_dvd
    (s : V) (terminal : Fin 3 → V)
    (demand : Fin 3 → ℝ) (commodity : Fin 3 → A → ℝ)
    (hdag : IsRankedDAG tail head)
    (hpositive : ∀ i, 0 < demand i)
    (hsorted : Antitone demand)
    (hdec : ∀ i,
      PathDecomposition tail head s (terminal i)
        (demand i) (commodity i))
    (hE03 : PublishedMS4ForDAG tail head s terminal)
    (hcounter :
      ¬ HasRoutingWithin tail head s terminal demand commodity (demand 0)) :
    ¬ RealDivides (demand 2) (demand 1) := by
  intro hdvd
  apply hcounter
  apply conjectureOne_of_chainTail tail head s terminal demand commodity
    hdag hpositive hsorted hdec
  constructor
  · intro i
    fin_cases i
    · simpa using hpositive (1 : Fin 3)
    · simpa using hpositive (2 : Fin 3)
  · intro i j hij
    fin_cases i <;> fin_cases j
    · simpa using realDivides_refl (demand 1)
    · simpa using hdvd
    · simp at hij
    · simpa using realDivides_refl (demand 2)
  · exact hE03

/-- Exact residual expression produced by the bottom-up construction. -/
theorem bottomUp_error_eq {n : ℕ}
    (demand : Fin (n + 2) → ℝ) :
    let rounded := bottomUpRounded demand
    rounded 0 + ∑ i, (demand i - rounded i) =
      demand 0 +
        ∑ j : Fin n,
          (demand j.succ.castSucc -
            rounded j.succ.castSucc) := by
  dsimp
  rw [Fin.sum_univ_succ]
  have hlast := (bottomUpRounded_is_chain demand).1
  rw [Fin.sum_univ_castSucc]
  have hidx :
      (Fin.last n).succ = (Fin.last (n + 1) : Fin (n + 2)) := by
    ext
    simp
  rw [hidx, hlast]
  ring

/-- B06's sharper residual formula before each residual is bounded by the
next original demand. -/
theorem generalResidualBound {n : ℕ}
    (s : V) (terminal : Fin (n + 2) → V)
    (demand : Fin (n + 2) → ℝ)
    (commodity : Fin (n + 2) → A → ℝ)
    (hdag : IsRankedDAG tail head)
    (hpositive : ∀ i, 0 < demand i)
    (hsorted : Antitone demand)
    (hdec : ∀ i,
      PathDecomposition tail head s (terminal i)
        (demand i) (commodity i))
    (hE03 : PublishedMS4ForDAG tail head s terminal) :
    let rounded := bottomUpRounded demand
    HasRoutingWithin tail head s terminal demand commodity
      (demand 0 +
        ∑ j : Fin n,
          (demand j.succ.castSucc -
            rounded j.succ.castSucc)) := by
  let rounded := bottomUpRounded demand
  have hprops :=
    bottomUpRounded_properties demand hpositive hsorted
  obtain ⟨route, hroute⟩ :=
    graphResidualRiding tail head s terminal demand rounded commodity
      hdag hpositive hdec (fun i => (hprops.1 i).2)
      hprops.2.2.1 hE03
  refine ⟨route, ?_⟩
  intro a
  rw [← bottomUp_error_eq demand]
  exact hroute a

/-- B06 / Theorem C: the graph-independent additive bound
`dmax + sum of all demands from the third largest onward`. -/
theorem generalAdditiveBound {n : ℕ}
    (s : V) (terminal : Fin (n + 2) → V)
    (demand : Fin (n + 2) → ℝ)
    (commodity : Fin (n + 2) → A → ℝ)
    (hdag : IsRankedDAG tail head)
    (hpositive : ∀ i, 0 < demand i)
    (hsorted : Antitone demand)
    (hdec : ∀ i,
      PathDecomposition tail head s (terminal i)
        (demand i) (commodity i))
    (hE03 : PublishedMS4ForDAG tail head s terminal) :
    HasRoutingWithin tail head s terminal demand commodity
      (demand 0 + ∑ j : Fin n, demand j.succ.succ) := by
  let rounded := bottomUpRounded demand
  have hprops :=
    bottomUpRounded_properties demand hpositive hsorted
  obtain ⟨route, hroute⟩ :=
    graphResidualRiding tail head s terminal demand rounded commodity
      hdag hpositive hdec (fun i => (hprops.1 i).2)
      hprops.2.2.1 hE03
  refine ⟨route, ?_⟩
  intro a
  apply (hroute a).trans
  rw [bottomUp_error_eq demand]
  apply add_le_add le_rfl
  apply Finset.sum_le_sum
  intro j _
  have hj := hprops.2.2.2 j.succ
  exact (le_of_lt hj.2.1).trans hj.2.2

/-- B07 / Corollary D: for three commodities the excess over `dmax` is
at most the smallest demand. -/
theorem k3WithinDmin
    (s : V) (terminal : Fin 3 → V)
    (demand : Fin 3 → ℝ) (commodity : Fin 3 → A → ℝ)
    (hdag : IsRankedDAG tail head)
    (hpositive : ∀ i, 0 < demand i)
    (hsorted : Antitone demand)
    (hdec : ∀ i,
      PathDecomposition tail head s (terminal i)
        (demand i) (commodity i))
    (hE03 : PublishedMS4ForDAG tail head s terminal) :
    HasRoutingWithin tail head s terminal demand commodity
      (demand 0 + demand 2) := by
  simpa [Fin.sum_univ_one] using
    (generalAdditiveBound tail head s terminal demand commodity
      hdag hpositive hsorted hdec hE03)

/-- Three-level divisibility chain with a freely chosen positive integer
multiplier and base. -/
noncomputable def k3Rounded
    (demand : Fin 3 → ℝ) (z : ℤ) (base : ℝ) : Fin 3 → ℝ :=
  Fin.cases
    ((⌊demand 0 / ((z : ℝ) * base)⌋ : ℝ) * ((z : ℝ) * base))
    (Fin.cases ((z : ℝ) * base) (fun _ => base))

@[simp] theorem k3Rounded_zero
    (demand : Fin 3 → ℝ) (z : ℤ) (base : ℝ) :
    k3Rounded demand z base 0 =
      (⌊demand 0 / ((z : ℝ) * base)⌋ : ℝ) *
        ((z : ℝ) * base) := rfl

@[simp] theorem k3Rounded_one
    (demand : Fin 3 → ℝ) (z : ℤ) (base : ℝ) :
    k3Rounded demand z base 1 = (z : ℝ) * base := rfl

@[simp] theorem k3Rounded_two
    (demand : Fin 3 → ℝ) (z : ℤ) (base : ℝ) :
    k3Rounded demand z base 2 = base := rfl

theorem k3Rounded_properties
    (demand : Fin 3 → ℝ) (z : ℤ) (base : ℝ)
    (hz : (1 : ℤ) ≤ z) (hbase : 0 < base)
    (he2 : (z : ℝ) * base ≤ demand 1)
    (he3 : base ≤ demand 2)
    (hsorted : Antitone demand) :
    (∀ i, 0 < k3Rounded demand z base i ∧
      k3Rounded demand z base i ≤ demand i) ∧
    PositiveDivisibilityChain (k3Rounded demand z base) := by
  have hzr : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
  have he2pos : 0 < (z : ℝ) * base := by positivity
  have hfloor :=
    floorRound_facts (demand 0) ((z : ℝ) * base)
      he2pos (he2.trans (hsorted (by decide : (0 : Fin 3) ≤ 1)))
  have hpoint :
      ∀ i, 0 < k3Rounded demand z base i ∧
        k3Rounded demand z base i ≤ demand i := by
    intro i
    fin_cases i
    · exact ⟨hfloor.1, hfloor.2.2.1⟩
    · exact ⟨he2pos, he2⟩
    · exact ⟨hbase, he3⟩
  refine ⟨hpoint, ⟨fun i => (hpoint i).1, ?_⟩⟩
  apply realDivides_all_of_adjacent
  intro i
  fin_cases i
  · exact ⟨⌊demand 0 / ((z : ℝ) * base)⌋, rfl⟩
  · exact ⟨z, rfl⟩

theorem k3Rounded_error_eq
    (demand : Fin 3 → ℝ) (z : ℤ) (base : ℝ) :
    k3Rounded demand z base 0 +
        ∑ i, (demand i - k3Rounded demand z base i) =
      demand 0 + (demand 1 - (z : ℝ) * base) +
        (demand 2 - base) := by
  rw [Fin.sum_univ_three]
  simp only [k3Rounded_zero, k3Rounded_one, k3Rounded_two]
  ring

/-- B08's parameterized chain statement: every admissible integer
multiplier and real base gives the displayed residual error. -/
theorem k3ParameterizedBound
    (s : V) (terminal : Fin 3 → V)
    (demand : Fin 3 → ℝ) (commodity : Fin 3 → A → ℝ)
    (z : ℤ) (base : ℝ)
    (hdag : IsRankedDAG tail head)
    (hpositive : ∀ i, 0 < demand i)
    (hsorted : Antitone demand)
    (hdec : ∀ i,
      PathDecomposition tail head s (terminal i)
        (demand i) (commodity i))
    (hz : (1 : ℤ) ≤ z) (hbase : 0 < base)
    (he2 : (z : ℝ) * base ≤ demand 1)
    (he3 : base ≤ demand 2)
    (hE03 : PublishedMS4ForDAG tail head s terminal) :
    HasRoutingWithin tail head s terminal demand commodity
      (demand 0 + (demand 1 - (z : ℝ) * base) +
        (demand 2 - base)) := by
  let rounded := k3Rounded demand z base
  have hprops :=
    k3Rounded_properties demand z base hz hbase he2 he3 hsorted
  obtain ⟨route, hroute⟩ :=
    graphResidualRiding tail head s terminal demand rounded commodity
      hdag hpositive hdec (fun i => (hprops.1 i).2)
      hprops.2 hE03
  refine ⟨route, ?_⟩
  intro a
  rw [← k3Rounded_error_eq demand z base]
  exact hroute a

/-- B08's literal `q ≥ 1` specialization from the paper.  The real chain
base is `min(d₃, d₂/q)`, so the excess is exactly
`d₂ + d₃ - (q+1) * min(d₃, d₂/q)`. -/
theorem k3ForEveryQ
    (s : V) (terminal : Fin 3 → V)
    (demand : Fin 3 → ℝ) (commodity : Fin 3 → A → ℝ)
    (q : ℕ) (hq : 1 ≤ q)
    (hdag : IsRankedDAG tail head)
    (hpositive : ∀ i, 0 < demand i)
    (hsorted : Antitone demand)
    (hdec : ∀ i,
      PathDecomposition tail head s (terminal i)
        (demand i) (commodity i))
    (hE03 : PublishedMS4ForDAG tail head s terminal) :
    HasRoutingWithin tail head s terminal demand commodity
      (demand 0 +
        (demand 1 + demand 2 -
          ((q : ℝ) + 1) * min (demand 2) (demand 1 / q))) := by
  let base : ℝ := min (demand 2) (demand 1 / q)
  have hqposNat : 0 < q := Nat.zero_lt_of_lt hq
  have hqpos : 0 < (q : ℝ) := by exact_mod_cast hqposNat
  have hbase : 0 < base := by
    exact lt_min (hpositive 2) (div_pos (hpositive 1) hqpos)
  have he2 : (q : ℝ) * base ≤ demand 1 := by
    calc
      (q : ℝ) * base ≤ (q : ℝ) * (demand 1 / q) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _)
          (le_of_lt hqpos)
      _ = demand 1 := by field_simp [ne_of_gt hqpos]
  have he3 : base ≤ demand 2 := min_le_left _ _
  have hqz : (1 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq
  obtain ⟨route, hroute⟩ :=
    k3ParameterizedBound tail head s terminal demand commodity
      (q : ℤ) base hdag hpositive hsorted hdec
      hqz hbase (by exact_mod_cast he2) he3 hE03
  refine ⟨route, ?_⟩
  intro a
  have herr :
      demand 0 + (demand 1 - (q : ℝ) * base) +
          (demand 2 - base) =
        demand 0 +
          (demand 1 + demand 2 - ((q : ℝ) + 1) * base) := by
    ring
  rw [← herr]
  simpa using hroute a

/-- B07's exact real floor-remainder specialization. -/
theorem k3WithinFloorRemainder
    (s : V) (terminal : Fin 3 → V)
    (demand : Fin 3 → ℝ) (commodity : Fin 3 → A → ℝ)
    (hdag : IsRankedDAG tail head)
    (hpositive : ∀ i, 0 < demand i)
    (hsorted : Antitone demand)
    (hdec : ∀ i,
      PathDecomposition tail head s (terminal i)
        (demand i) (commodity i))
    (hE03 : PublishedMS4ForDAG tail head s terminal) :
    HasRoutingWithin tail head s terminal demand commodity
      (demand 0 +
        (demand 1 -
          (⌊demand 1 / demand 2⌋ : ℝ) * demand 2)) := by
  have h21 : demand 2 ≤ demand 1 :=
    hsorted (by decide : (1 : Fin 3) ≤ 2)
  have hz : (1 : ℤ) ≤ ⌊demand 1 / demand 2⌋ := by
    rw [Int.le_floor]
    norm_num
    exact (le_div_iff₀ (hpositive 2)).2 (by simpa using h21)
  have he2 :
      (⌊demand 1 / demand 2⌋ : ℝ) * demand 2 ≤ demand 1 :=
    (floorRound_facts (demand 1) (demand 2)
      (hpositive 2) h21).2.2.1
  simpa using
    (k3ParameterizedBound tail head s terminal demand commodity
      ⌊demand 1 / demand 2⌋ (demand 2)
      hdag hpositive hsorted hdec hz (hpositive 2)
      he2 le_rfl hE03)

/-- Literal strict form of Corollary D:
`|y-x| < dmax + dmin` on every arc. -/
theorem k3StrictlyWithinDmin
    (s : V) (terminal : Fin 3 → V)
    (demand : Fin 3 → ℝ) (commodity : Fin 3 → A → ℝ)
    (hdag : IsRankedDAG tail head)
    (hpositive : ∀ i, 0 < demand i)
    (hsorted : Antitone demand)
    (hdec : ∀ i,
      PathDecomposition tail head s (terminal i)
        (demand i) (commodity i))
    (hE03 : PublishedMS4ForDAG tail head s terminal) :
    HasRoutingStrictlyWithin tail head s terminal demand commodity
      (demand 0 + demand 2) := by
  obtain ⟨route, hroute⟩ :=
    k3WithinFloorRemainder tail head s terminal demand commodity
      hdag hpositive hsorted hdec hE03
  refine ⟨route, ?_⟩
  intro a
  apply (hroute a).trans_lt
  have h21 : demand 2 ≤ demand 1 :=
    hsorted (by decide : (1 : Fin 3) ≤ 2)
  have hrem :=
    (floorRound_facts (demand 1) (demand 2)
      (hpositive 2) h21).2.2.2.2
  linarith

/-- The sharper floor-dependent estimate quoted in B08: the two neighboring
floor multipliers contain a chain whose two tail residuals sum to at most
`v / (floor (u/v) + 2)`. -/
theorem neighboringFloorRemaindersSharp (u v : ℝ)
    (hv : 0 < v) (hvu : v ≤ u) :
    ∃ z : ℤ, ∃ base : ℝ,
      (1 : ℤ) ≤ z ∧ 0 < base ∧
      (z : ℝ) * base ≤ u ∧ base ≤ v ∧
      (u - (z : ℝ) * base) + (v - base) ≤
        v / ((⌊u / v⌋ : ℝ) + 2) := by
  let qz : ℤ := ⌊u / v⌋
  let q : ℝ := (qz : ℝ)
  let delta : ℝ := u / v - q
  have hqz : (1 : ℤ) ≤ qz := by
    dsimp [qz]
    rw [Int.le_floor]
    norm_num
    exact (le_div_iff₀ hv).2 (by simpa using hvu)
  have hq : (1 : ℝ) ≤ q := by
    dsimp [q]
    exact_mod_cast hqz
  have hqfloor : q ≤ u / v := by
    dsimp [q, qz]
    exact Int.floor_le _
  have hqlt : u / v < q + 1 := by
    dsimp [q, qz]
    exact Int.lt_floor_add_one _
  have hden1 : 0 < q + 1 := by linarith
  have hden2 : 0 < q + 2 := by linarith
  by_cases hcase : delta ≤ 1 / (q + 2)
  · refine ⟨qz, v, hqz, hv, ?_, le_rfl, ?_⟩
    · have h := mul_le_mul_of_nonneg_right hqfloor (le_of_lt hv)
      rw [div_mul_cancel₀ u (ne_of_gt hv)] at h
      simpa [q] using h
    · have hid : u - q * v = delta * v := by
        dsimp [delta]
        field_simp [ne_of_gt hv]
      have hmul :=
        mul_le_mul_of_nonneg_right hcase (le_of_lt hv)
      rw [← hid] at hmul
      calc
        (u - (qz : ℝ) * v) + (v - v) = delta * v := by
          rw [hid]
          ring
        _ ≤ v * (1 / (q + 2)) := by
          nlinarith [hmul]
        _ = v / ((⌊u / v⌋ : ℝ) + 2) := by
          dsimp [q, qz]
          ring
  · have hdelta : 1 / (q + 2) < delta := lt_of_not_ge hcase
    refine ⟨qz + 1, u / (q + 1), by omega, ?_, ?_, ?_, ?_⟩
    · have hu : 0 < u := lt_of_lt_of_le hv hvu
      positivity
    · have hcast : ((qz + 1 : ℤ) : ℝ) = q + 1 := by simp [q]
      rw [hcast]
      field_simp [ne_of_gt hden1]
      exact le_rfl
    · apply le_of_lt
      apply (div_lt_iff₀ hden1).2
      have hu := (div_lt_iff₀ hv).1 hqlt
      nlinarith
    · have hprod : 1 < delta * (q + 2) :=
        (div_lt_iff₀ hden2).1 hdelta
      have hcross :
          (1 - delta) * (q + 2) < 1 * (q + 1) := by
        nlinarith
      have hratio :
          (1 - delta) / (q + 1) < (1 : ℝ) / (q + 2) :=
        (div_lt_div_iff₀ hden1 hden2).2 hcross
      have hid : v - u / (q + 1) =
          v * ((1 - delta) / (q + 1)) := by
        dsimp [delta]
        field_simp [ne_of_gt hv, ne_of_gt hden1] <;> ring
      have hmul := mul_lt_mul_of_pos_left hratio hv
      rw [← hid] at hmul
      have he2 :
          ((qz + 1 : ℤ) : ℝ) * (u / (q + 1)) = u := by
        have hcast : ((qz + 1 : ℤ) : ℝ) = q + 1 := by simp [q]
        rw [hcast]
        field_simp [ne_of_gt hden1]
      rw [he2, sub_self, zero_add]
      calc
        v - u / (q + 1) ≤ v * (1 / (q + 2)) :=
          le_of_lt hmul
        _ = v / ((⌊u / v⌋ : ℝ) + 2) := by
          dsimp [q, qz]
          ring

/-- The floor-dependent estimate implies the simpler `v/3` bound because
`floor (u/v) ≥ 1`. -/
theorem neighboringFloorRemainders (u v : ℝ)
    (hv : 0 < v) (hvu : v ≤ u) :
    ∃ z : ℤ, ∃ base : ℝ,
      (1 : ℤ) ≤ z ∧ 0 < base ∧
      (z : ℝ) * base ≤ u ∧ base ≤ v ∧
      (u - (z : ℝ) * base) + (v - base) ≤ v / 3 := by
  obtain ⟨z, base, hz, hbase, he2, he3, hres⟩ :=
    neighboringFloorRemaindersSharp u v hv hvu
  refine ⟨z, base, hz, hbase, he2, he3, hres.trans ?_⟩
  have hfloor : (1 : ℤ) ≤ ⌊u / v⌋ := by
    rw [Int.le_floor]
    norm_num
    exact (le_div_iff₀ hv).2 (by simpa using hvu)
  have hden :
      (3 : ℝ) ≤ (⌊u / v⌋ : ℝ) + 2 := by
    exact_mod_cast (show (3 : ℤ) ≤ ⌊u / v⌋ + 2 by omega)
  have hrecip :
      1 / ((⌊u / v⌋ : ℝ) + 2) ≤ (1 : ℝ) / 3 :=
    one_div_le_one_div_of_le (by norm_num) hden
  calc
    v / ((⌊u / v⌋ : ℝ) + 2) =
        v * (1 / ((⌊u / v⌋ : ℝ) + 2)) := by ring
    _ ≤ v * ((1 : ℝ) / 3) :=
      mul_le_mul_of_nonneg_left hrecip (le_of_lt hv)
    _ = v / 3 := by ring

/-- B08's sharper graph-level conclusion before weakening the denominator
to `3`. -/
theorem k3WithinSharpFloor
    (s : V) (terminal : Fin 3 → V)
    (demand : Fin 3 → ℝ) (commodity : Fin 3 → A → ℝ)
    (hdag : IsRankedDAG tail head)
    (hpositive : ∀ i, 0 < demand i)
    (hsorted : Antitone demand)
    (hdec : ∀ i,
      PathDecomposition tail head s (terminal i)
        (demand i) (commodity i))
    (hE03 : PublishedMS4ForDAG tail head s terminal) :
    HasRoutingWithin tail head s terminal demand commodity
      (demand 0 +
        demand 2 / ((⌊demand 1 / demand 2⌋ : ℝ) + 2)) := by
  have h21 : demand 2 ≤ demand 1 :=
    hsorted (by decide : (1 : Fin 3) ≤ 2)
  obtain ⟨z, base, hz, hbase, he2, he3, hres⟩ :=
    neighboringFloorRemaindersSharp (demand 1) (demand 2)
      (hpositive 2) h21
  obtain ⟨route, hroute⟩ :=
    k3ParameterizedBound tail head s terminal demand commodity
      z base hdag hpositive hsorted hdec hz hbase he2 he3 hE03
  refine ⟨route, ?_⟩
  intro a
  apply (hroute a).trans
  linarith

/-- B08 / Corollary D′: every three-commodity instance has an
unsplittable routing within `dmax + dmin/3`. -/
theorem k3WithinDminThird
    (s : V) (terminal : Fin 3 → V)
    (demand : Fin 3 → ℝ) (commodity : Fin 3 → A → ℝ)
    (hdag : IsRankedDAG tail head)
    (hpositive : ∀ i, 0 < demand i)
    (hsorted : Antitone demand)
    (hdec : ∀ i,
      PathDecomposition tail head s (terminal i)
        (demand i) (commodity i))
    (hE03 : PublishedMS4ForDAG tail head s terminal) :
    HasRoutingWithin tail head s terminal demand commodity
      (demand 0 + demand 2 / 3) := by
  have h21 : demand 2 ≤ demand 1 :=
    hsorted (by decide : (1 : Fin 3) ≤ 2)
  obtain ⟨z, base, hz, hbase, he2, he3, hres⟩ :=
    neighboringFloorRemainders (demand 1) (demand 2)
      (hpositive 2) h21
  obtain ⟨route, hroute⟩ :=
    k3ParameterizedBound tail head s terminal demand commodity
      z base hdag hpositive hsorted hdec hz hbase he2 he3 hE03
  refine ⟨route, ?_⟩
  intro a
  apply (hroute a).trans
  linarith

end GlobalBounds

end Msverify.EstablishedBounds

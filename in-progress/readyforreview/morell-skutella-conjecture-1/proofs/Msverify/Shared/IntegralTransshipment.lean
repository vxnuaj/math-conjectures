/-
# IntegralTransshipment.lean — Gale--Hoffman feasibility

This module proves finite integral bounded-transshipment sufficiency by a
fully explicit reduction to `IntegralMaxFlow.lean`.  It also formalizes the
finite big-M reduction for optional (`none` = infinite) upper bounds.
-/
import Msverify.Shared.IntegralMaxFlow
import Msverify.Shared.FiniteSumEquality

namespace Msverify

variable {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V]
variable (tail head : A → V)

theorem sum_div_eq_zero (flow : A → ℤ) :
    ∑ v, div tail head flow v = 0 := by
  classical
  have h := crossing_identity tail head flow (Finset.univ : Finset V)
  simpa [outCut, inCut] using h

def intPositive (z : ℤ) : ℤ := max z 0

def intNegative (z : ℤ) : ℤ := max (-z) 0

theorem intPositive_nonneg (z : ℤ) : 0 ≤ intPositive z := by
  unfold intPositive
  omega

theorem intNegative_nonneg (z : ℤ) : 0 ≤ intNegative z := by
  unfold intNegative
  omega

theorem intPositive_sub_intNegative (z : ℤ) :
    intPositive z - intNegative z = z := by
  unfold intPositive intNegative
  omega

/-- Balance after subtracting the lower-bound arc function. -/
def shiftedBalance (lower : A → ℤ) (b : V → ℤ) (v : V) : ℤ :=
  b v - div tail head lower v

/-- Two fresh vertices, represented by the two values of `Fin 2`. -/
abbrev AuxVertex (V : Type*) := V ⊕ Fin 2

/-- Original arcs, one super-source arc per vertex, and one super-sink arc
per vertex. Zero-capacity auxiliary arcs are retained to keep the type
uniform. -/
abbrev AuxArc (A V : Type*) := A ⊕ (V ⊕ V)

def auxSource : AuxVertex V := Sum.inr 0

def auxSink : AuxVertex V := Sum.inr 1

def auxTail (tail : A → V) : AuxArc A V → AuxVertex V
  | Sum.inl a => Sum.inl (tail a)
  | Sum.inr (Sum.inl _) => auxSource
  | Sum.inr (Sum.inr v) => Sum.inl v

def auxHead (head : A → V) : AuxArc A V → AuxVertex V
  | Sum.inl a => Sum.inl (head a)
  | Sum.inr (Sum.inl v) => Sum.inl v
  | Sum.inr (Sum.inr _) => auxSink

def auxCapacity (lower upper : A → ℤ) (b : V → ℤ) :
    AuxArc A V → ℤ
  | Sum.inl a => upper a - lower a
  | Sum.inr (Sum.inl v) =>
      intPositive (shiftedBalance tail head lower b v)
  | Sum.inr (Sum.inr v) =>
      intNegative (shiftedBalance tail head lower b v)

def originalVertices (W : Finset (AuxVertex V)) : Finset V :=
  Finset.univ.filter (fun v => Sum.inl v ∈ W)

theorem aux_outCut_capacity
    (lower upper : A → ℤ) (b : V → ℤ)
    (W : Finset (AuxVertex V))
    (hsource : auxSource ∈ W) (hsink : auxSink ∉ W) :
    (∑ e ∈ outCut (auxTail tail) (auxHead head) W,
        auxCapacity tail head lower upper b e) =
      (∑ a ∈ outCut tail head (originalVertices W),
          (upper a - lower a)) +
        (∑ v ∈ (originalVertices W)ᶜ,
          intPositive (shiftedBalance tail head lower b v)) +
        ∑ v ∈ originalVertices W,
          intNegative (shiftedBalance tail head lower b v) := by
  classical
  have hsource' :
      (Sum.inr (0 : Fin 2) : AuxVertex V) ∈ W := hsource
  have hsink' :
      (Sum.inr (1 : Fin 2) : AuxVertex V) ∉ W := hsink
  simp only [outCut, Finset.sum_filter]
  simp only [Fintype.sum_sum_type]
  simp [auxTail, auxHead, auxCapacity, originalVertices,
    auxSource, auxSink, hsource', hsink', Finset.sum_filter, add_assoc]

theorem sum_shiftedBalance_eq_zero
    {lower : A → ℤ} {b : V → ℤ} (hb : (∑ v, b v) = 0) :
    (∑ v, shiftedBalance tail head lower b v) = 0 := by
  unfold shiftedBalance
  rw [Finset.sum_sub_distrib, hb, sum_div_eq_zero, sub_zero]

theorem sum_intPositive_eq_sum_intNegative
    {lower : A → ℤ} {b : V → ℤ}
    (hzero : (∑ v, shiftedBalance tail head lower b v) = 0) :
    (∑ v, intPositive (shiftedBalance tail head lower b v)) =
      ∑ v, intNegative (shiftedBalance tail head lower b v) := by
  have hdecomp :
      (∑ v, intPositive (shiftedBalance tail head lower b v)) -
          (∑ v, intNegative (shiftedBalance tail head lower b v)) =
        ∑ v, shiftedBalance tail head lower b v := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro v _
    exact intPositive_sub_intNegative _
  omega

omit [Fintype V] in
theorem shifted_cut_condition
    {lower upper : A → ℤ} {b : V → ℤ}
    (hcut : ∀ S : Finset V,
      (∑ v ∈ S, b v) ≤
        (∑ a ∈ outCut tail head S, upper a) -
          ∑ a ∈ inCut tail head S, lower a) :
    ∀ S : Finset V,
      (∑ v ∈ S, shiftedBalance tail head lower b v) ≤
        ∑ a ∈ outCut tail head S, (upper a - lower a) := by
  intro S
  have hcross := crossing_identity tail head lower S
  have hb := hcut S
  simp_rw [shiftedBalance]
  rw [Finset.sum_sub_distrib]
  rw [hcross]
  rw [Finset.sum_sub_distrib]
  omega

theorem aux_cut_condition
    {lower upper : A → ℤ} {b : V → ℤ}
    (hzero : (∑ v, shiftedBalance tail head lower b v) = 0)
    (hshiftCut : ∀ S : Finset V,
      (∑ v ∈ S, shiftedBalance tail head lower b v) ≤
        ∑ a ∈ outCut tail head S, (upper a - lower a)) :
    ∀ W : Finset (AuxVertex V),
      auxSource ∈ W → auxSink ∉ W →
        (∑ v, intPositive (shiftedBalance tail head lower b v)) ≤
          ∑ e ∈ outCut (auxTail tail) (auxHead head) W,
            auxCapacity tail head lower upper b e := by
  classical
  intro W hsource hsink
  let S := originalVertices W
  have hposneg :=
    sum_intPositive_eq_sum_intNegative tail head hzero
  have hinside :
      (∑ v ∈ S, shiftedBalance tail head lower b v) =
        (∑ v ∈ S, intPositive (shiftedBalance tail head lower b v)) -
          ∑ v ∈ S, intNegative (shiftedBalance tail head lower b v) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro v _
    exact (intPositive_sub_intNegative _).symm
  have hpartition :
      (∑ v ∈ S, intPositive (shiftedBalance tail head lower b v)) +
          (∑ v ∈ Sᶜ, intPositive (shiftedBalance tail head lower b v)) =
        ∑ v, intPositive (shiftedBalance tail head lower b v) := by
    have hcompl :
        Sᶜ = Finset.univ.filter (fun v : V => v ∉ S) := by
      ext v
      simp
    rw [hcompl]
    simpa using
      (Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun v : V => v ∈ S)
        (fun v => intPositive (shiftedBalance tail head lower b v)))
  have hshift := hshiftCut S
  rw [hinside] at hshift
  rw [aux_outCut_capacity tail head lower upper b W hsource hsink]
  change
    (∑ v, intPositive (shiftedBalance tail head lower b v)) ≤
      (∑ a ∈ outCut tail head S, (upper a - lower a)) +
        (∑ v ∈ Sᶜ, intPositive (shiftedBalance tail head lower b v)) +
          ∑ v ∈ S, intNegative (shiftedBalance tail head lower b v)
  omega

omit [Fintype V] in
theorem auxCapacity_nonneg
    {lower upper : A → ℤ} {b : V → ℤ}
    (hlowerUpper : ∀ a, lower a ≤ upper a) :
    ∀ e, 0 ≤ auxCapacity tail head lower upper b e := by
  rintro (a | v | v)
  · simp [auxCapacity]
    exact hlowerUpper a
  · exact intPositive_nonneg _
  · exact intNegative_nonneg _

theorem div_auxSource (flow : AuxArc A V → ℤ) :
    div (auxTail tail) (auxHead head) flow auxSource =
      ∑ v, flow (Sum.inr (Sum.inl v)) := by
  classical
  unfold div
  simp only [Finset.sum_filter, Fintype.sum_sum_type]
  simp [auxTail, auxHead, auxSource, auxSink]

theorem div_auxSink (flow : AuxArc A V → ℤ) :
    div (auxTail tail) (auxHead head) flow auxSink =
      -(∑ v, flow (Sum.inr (Sum.inr v))) := by
  classical
  unfold div
  simp only [Finset.sum_filter, Fintype.sum_sum_type]
  simp [auxTail, auxHead, auxSource, auxSink]

theorem div_auxOriginal (flow : AuxArc A V → ℤ) (v : V) :
    div (auxTail tail) (auxHead head) flow (Sum.inl v) =
      div tail head (fun a => flow (Sum.inl a)) v +
        flow (Sum.inr (Sum.inr v)) -
          flow (Sum.inr (Sum.inl v)) := by
  classical
  unfold div
  simp only [Finset.sum_filter, Fintype.sum_sum_type]
  simp [auxTail, auxHead, auxSource, auxSink]
  ring

omit [Fintype V] in
theorem div_pointwise_add (f g : A → ℤ) (v : V) :
    div tail head (fun a => f a + g a) v =
      div tail head f v + div tail head g v := by
  classical
  unfold div
  simp_rw [Finset.sum_add_distrib]
  ring

/-- **Finite-upper Gale--Hoffman sufficiency.** The lower bounds may be
arbitrary integers here; the external E02 interface additionally assumes
they are nonnegative. -/
theorem boundedTransshipment_of_cut
    {lower upper : A → ℤ} {b : V → ℤ}
    (hlowerUpper : ∀ a, lower a ≤ upper a)
    (hb : (∑ v, b v) = 0)
    (hcut : ∀ S : Finset V,
      (∑ v ∈ S, b v) ≤
        (∑ a ∈ outCut tail head S, upper a) -
          ∑ a ∈ inCut tail head S, lower a) :
    ∃ flow : A → ℤ,
      (∀ a, lower a ≤ flow a ∧ flow a ≤ upper a) ∧
        ∀ v, div tail head flow v = b v := by
  classical
  let total : ℤ :=
    ∑ v, intPositive (shiftedBalance tail head lower b v)
  have htotalNonneg : 0 ≤ total := by
    exact Finset.sum_nonneg fun v _ => intPositive_nonneg _
  have hshiftZero :
      (∑ v, shiftedBalance tail head lower b v) = 0 :=
    sum_shiftedBalance_eq_zero tail head hb
  have hshiftCut :
      ∀ S : Finset V,
        (∑ v ∈ S, shiftedBalance tail head lower b v) ≤
          ∑ a ∈ outCut tail head S, (upper a - lower a) :=
    shifted_cut_condition tail head hcut
  have hauxCap :
      ∀ e, 0 ≤ auxCapacity tail head lower upper b e :=
    auxCapacity_nonneg tail head hlowerUpper
  have hauxCut :
      ∀ W : Finset (AuxVertex V),
        auxSource ∈ W → auxSink ∉ W →
          total ≤
            ∑ e ∈ outCut (auxTail tail) (auxHead head) W,
              auxCapacity tail head lower upper b e := by
    intro W hsource hsink
    exact aux_cut_condition tail head hshiftZero hshiftCut W hsource hsink
  have hsourceSink : (auxSource : AuxVertex V) ≠ auxSink := by
    simp [auxSource, auxSink]
  obtain ⟨auxFlow, hauxBound, hauxDiv⟩ :=
    integralSTFlow_of_cut (auxTail tail) (auxHead head)
      hsourceSink htotalNonneg hauxCap hauxCut
  have hsourceValue :
      div (auxTail tail) (auxHead head) auxFlow auxSource = total := by
    rw [hauxDiv]
    simp [endpointBalance, auxSource, auxSink]
  have hsupplySum :
      (∑ v, auxFlow (Sum.inr (Sum.inl v))) =
        ∑ v, intPositive (shiftedBalance tail head lower b v) := by
    rw [← div_auxSource tail head auxFlow, hsourceValue]
  have hsupplySat :
      ∀ v, auxFlow (Sum.inr (Sum.inl v)) =
        intPositive (shiftedBalance tail head lower b v) := by
    have hle :
        ∀ v ∈ (Finset.univ : Finset V),
          auxFlow (Sum.inr (Sum.inl v)) ≤
            intPositive (shiftedBalance tail head lower b v) := by
      intro v _
      exact (hauxBound (Sum.inr (Sum.inl v))).2
    have hsum :
        (∑ v ∈ (Finset.univ : Finset V),
            intPositive (shiftedBalance tail head lower b v)) ≤
          ∑ v ∈ (Finset.univ : Finset V),
            auxFlow (Sum.inr (Sum.inl v)) := by
      simpa using le_of_eq hsupplySum.symm
    have hall := eq_of_pointwise_le_of_sum_le hle hsum
    intro v
    exact (hall v (Finset.mem_univ v)).symm
  have hsinkValue :
      div (auxTail tail) (auxHead head) auxFlow auxSink = -total := by
    rw [hauxDiv]
    simp [endpointBalance, auxSource, auxSink]
  have hdemandSum :
      (∑ v, auxFlow (Sum.inr (Sum.inr v))) =
        ∑ v, intNegative (shiftedBalance tail head lower b v) := by
    have hposneg :=
      sum_intPositive_eq_sum_intNegative tail head hshiftZero
    have hsinkFormula := div_auxSink tail head auxFlow
    rw [hsinkValue] at hsinkFormula
    change
      (∑ v, auxFlow (Sum.inr (Sum.inr v))) =
        ∑ v, intNegative (shiftedBalance tail head lower b v)
    dsimp [total] at hsinkFormula
    omega
  have hdemandSat :
      ∀ v, auxFlow (Sum.inr (Sum.inr v)) =
        intNegative (shiftedBalance tail head lower b v) := by
    have hle :
        ∀ v ∈ (Finset.univ : Finset V),
          auxFlow (Sum.inr (Sum.inr v)) ≤
            intNegative (shiftedBalance tail head lower b v) := by
      intro v _
      exact (hauxBound (Sum.inr (Sum.inr v))).2
    have hsum :
        (∑ v ∈ (Finset.univ : Finset V),
            intNegative (shiftedBalance tail head lower b v)) ≤
          ∑ v ∈ (Finset.univ : Finset V),
            auxFlow (Sum.inr (Sum.inr v)) := by
      simpa using le_of_eq hdemandSum.symm
    have hall := eq_of_pointwise_le_of_sum_le hle hsum
    intro v
    exact (hall v (Finset.mem_univ v)).symm
  let residualFlow : A → ℤ := fun a => auxFlow (Sum.inl a)
  have hresidualBound :
      ∀ a, 0 ≤ residualFlow a ∧
        residualFlow a ≤ upper a - lower a := by
    intro a
    exact hauxBound (Sum.inl a)
  have hresidualDiv :
      ∀ v, div tail head residualFlow v =
        shiftedBalance tail head lower b v := by
    intro v
    have horiginalZero :
        div (auxTail tail) (auxHead head) auxFlow (Sum.inl v) = 0 := by
      rw [hauxDiv]
      simp [endpointBalance, auxSource, auxSink]
    rw [div_auxOriginal tail head] at horiginalZero
    change
      div tail head residualFlow v +
          auxFlow (Sum.inr (Sum.inr v)) -
            auxFlow (Sum.inr (Sum.inl v)) = 0 at horiginalZero
    rw [hdemandSat, hsupplySat] at horiginalZero
    have hdecomp :=
      intPositive_sub_intNegative
        (shiftedBalance tail head lower b v)
    omega
  let flow : A → ℤ := fun a => lower a + residualFlow a
  refine ⟨flow, ?_, ?_⟩
  · intro a
    have hrange := hresidualBound a
    dsimp [flow]
    omega
  · intro v
    change div tail head (fun a => lower a + residualFlow a) v = b v
    rw [div_pointwise_add, hresidualDiv]
    unfold shiftedBalance
    omega

/-- `none` represents the upper bound `+∞`; `some u` is the finite bound
`u`. -/
abbrev ExtendedUpper := Option ℤ

/-- Feasibility with finite or infinite upper bounds. -/
def ExtendedBoundedTransshipment
    (lower : A → ℤ) (upper : A → ExtendedUpper)
    (b : V → ℤ) (flow : A → ℤ) : Prop :=
  (∀ a, lower a ≤ flow a ∧
      ∀ u, upper a = some u → flow a ≤ u) ∧
    ∀ v, div tail head flow v = b v

/-- Exact cut interpretation for optional upper bounds. A cut with an
infinite-upper outgoing arc has an automatically infinite right side;
otherwise every outgoing upper bound is read through `Option.getD`. -/
def ExtendedHoffmanCutCondition
    (lower : A → ℤ) (upper : A → ExtendedUpper)
    (b : V → ℤ) : Prop :=
  ∀ S : Finset V,
    (∃ a ∈ outCut tail head S, upper a = none) ∨
      (∑ v ∈ S, b v) ≤
        (∑ a ∈ outCut tail head S, (upper a).getD 0) -
          ∑ a ∈ inCut tail head S, lower a

/-- Valid nonnegative lower bounds and compatible finite upper bounds. -/
def ExtendedBoundsValid
    (lower : A → ℤ) (upper : A → ExtendedUpper) : Prop :=
  ∀ a, 0 ≤ lower a ∧
    ∀ u, upper a = some u → lower a ≤ u

omit [Fintype V] in
theorem extendedBoundedTransshipment_implies_cut
    {lower : A → ℤ} {upper : A → ExtendedUpper}
    {b : V → ℤ} {flow : A → ℤ}
    (hflow :
      ExtendedBoundedTransshipment tail head lower upper b flow) :
    ExtendedHoffmanCutCondition tail head lower upper b := by
  classical
  intro S
  by_cases hinfinite :
      ∃ a ∈ outCut tail head S, upper a = none
  · exact Or.inl hinfinite
  · right
    have hout :
        (∑ a ∈ outCut tail head S, flow a) ≤
          ∑ a ∈ outCut tail head S, (upper a).getD 0 := by
      apply Finset.sum_le_sum
      intro a ha
      cases hupper : upper a with
      | none =>
          exact (hinfinite ⟨a, ha, hupper⟩).elim
      | some u =>
          simpa [hupper] using (hflow.1 a).2 u hupper
    have hin :
        (∑ a ∈ inCut tail head S, lower a) ≤
          ∑ a ∈ inCut tail head S, flow a := by
      apply Finset.sum_le_sum
      intro a _
      exact (hflow.1 a).1
    calc
      (∑ v ∈ S, b v) =
          ∑ v ∈ S, div tail head flow v := by
            apply Finset.sum_congr rfl
            intro v _
            rw [hflow.2 v]
      _ = (∑ a ∈ outCut tail head S, flow a) -
          ∑ a ∈ inCut tail head S, flow a :=
        crossing_identity tail head flow S
      _ ≤ (∑ a ∈ outCut tail head S, (upper a).getD 0) -
          ∑ a ∈ inCut tail head S, lower a :=
        sub_le_sub hout hin

/-- **Gale--Hoffman with `+∞` upper bounds.** This is the finite big-M
reduction: replacing every infinite upper bound by
`∑ᵥ |bᵥ| + ∑ₐ lowerₐ` preserves every required finite cut inequality. -/
theorem extendedBoundedTransshipment_of_cut
    {lower : A → ℤ} {upper : A → ExtendedUpper}
    {b : V → ℤ}
    (hvalid : ExtendedBoundsValid lower upper)
    (hb : (∑ v, b v) = 0)
    (hcut : ExtendedHoffmanCutCondition tail head lower upper b) :
    ∃ flow : A → ℤ,
      ExtendedBoundedTransshipment tail head lower upper b flow := by
  classical
  let bigM : ℤ := (∑ v, |b v|) + ∑ a, lower a
  let finiteUpper : A → ℤ :=
    fun a => (upper a).getD bigM
  have hlowerNonneg : ∀ a, 0 ≤ lower a :=
    fun a => (hvalid a).1
  have hlowerSumNonneg : 0 ≤ ∑ a, lower a :=
    Finset.sum_nonneg fun a _ => hlowerNonneg a
  have habsSumNonneg : 0 ≤ ∑ v, |b v| :=
    Finset.sum_nonneg fun v _ => abs_nonneg (b v)
  have hfiniteBounds : ∀ a, lower a ≤ finiteUpper a := by
    intro a
    cases hupper : upper a with
    | none =>
        have hsingle :
            lower a ≤ ∑ x, lower x := by
          exact Finset.single_le_sum
            (fun x _ => hlowerNonneg x) (Finset.mem_univ a)
        simp [finiteUpper, hupper, bigM]
        omega
    | some u =>
        simpa [finiteUpper, hupper] using (hvalid a).2 u hupper
  have hfiniteNonneg : ∀ a, 0 ≤ finiteUpper a := by
    intro a
    exact le_trans (hlowerNonneg a) (hfiniteBounds a)
  have hfiniteCut :
      ∀ S : Finset V,
        (∑ v ∈ S, b v) ≤
          (∑ a ∈ outCut tail head S, finiteUpper a) -
            ∑ a ∈ inCut tail head S, lower a := by
    intro S
    by_cases hinfinite :
        ∃ a ∈ outCut tail head S, upper a = none
    · obtain ⟨a₀, ha₀, hupper₀⟩ := hinfinite
      have hMout :
          bigM ≤ ∑ a ∈ outCut tail head S, finiteUpper a := by
        have hsingle :
            finiteUpper a₀ ≤
              ∑ a ∈ outCut tail head S, finiteUpper a := by
          exact Finset.single_le_sum
            (fun a _ => hfiniteNonneg a) ha₀
        simpa [finiteUpper, hupper₀] using hsingle
      have hLowerIn :
          (∑ a ∈ inCut tail head S, lower a) ≤
            ∑ a, lower a :=
        Finset.sum_le_univ_sum_of_nonneg
          (fun a => hlowerNonneg a)
      have hbAbs :
          (∑ v ∈ S, b v) ≤ ∑ v, |b v| := by
        calc
          (∑ v ∈ S, b v) ≤ ∑ v ∈ S, |b v| := by
            exact Finset.sum_le_sum fun v _ => le_abs_self (b v)
          _ ≤ ∑ v, |b v| :=
            Finset.sum_le_univ_sum_of_nonneg
              (fun v => abs_nonneg (b v))
      dsimp [bigM] at hMout
      omega
    · have hfiniteGiven := (hcut S).resolve_left hinfinite
      have houtEq :
          (∑ a ∈ outCut tail head S, finiteUpper a) =
            ∑ a ∈ outCut tail head S, (upper a).getD 0 := by
        apply Finset.sum_congr rfl
        intro a ha
        cases hupper : upper a with
        | none =>
            exact (hinfinite ⟨a, ha, hupper⟩).elim
        | some u =>
            simp [finiteUpper, hupper]
      rwa [houtEq]
  obtain ⟨flow, hflowBounds, hflowDiv⟩ :=
    boundedTransshipment_of_cut tail head hfiniteBounds hb hfiniteCut
  refine ⟨flow, ?_, hflowDiv⟩
  intro a
  refine ⟨(hflowBounds a).1, ?_⟩
  intro u hupper
  have hu := (hflowBounds a).2
  simpa [finiteUpper, hupper] using hu

/-- Exact `+∞`-upper E02 equivalence. -/
theorem extendedBoundedTransshipment_iff_cut
    {lower : A → ℤ} {upper : A → ExtendedUpper}
    {b : V → ℤ}
    (hvalid : ExtendedBoundsValid lower upper)
    (hb : (∑ v, b v) = 0) :
    (∃ flow : A → ℤ,
      ExtendedBoundedTransshipment tail head lower upper b flow) ↔
        ExtendedHoffmanCutCondition tail head lower upper b := by
  constructor
  · rintro ⟨flow, hflow⟩
    exact extendedBoundedTransshipment_implies_cut tail head hflow
  · exact extendedBoundedTransshipment_of_cut tail head hvalid hb

end Msverify

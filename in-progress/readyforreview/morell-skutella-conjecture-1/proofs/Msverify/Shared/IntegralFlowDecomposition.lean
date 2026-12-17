/-
# IntegralFlowDecomposition.lean — floor/ceiling convex decomposition

This file proves the exact integrality ingredient called Theorem 1 in
Morell--Skutella.  No total-unimodularity theorem is assumed.  The
existence of an integer point in each coordinate face follows from the
already verified integral Gale--Hoffman theorem; a finite ray induction
then supplies explicit convex coefficients.
-/
import Msverify.Shared.FiniteProbability
import Msverify.Shared.SSUF

namespace Msverify

variable {V A : Type*} [Fintype V] [Fintype A]
variable [DecidableEq V] [DecidableEq A]
variable (tail head : A → V)

/-- Integer assignments in a coordinate box. -/
abbrev IntBoxAssignment (lower upper : A → ℤ) :=
  ∀ a, Set.Icc (lower a) (upper a)

/-- Integer box assignments with the prescribed divergence. -/
def IntegralBoxFlow (lower upper : A → ℤ) (balance : V → ℤ) :=
  {g : IntBoxAssignment lower upper //
    ∀ v, div tail head (fun a => (g a : ℤ)) v = balance v}

namespace IntegralBoxFlow

variable {tail head}
variable {lower upper : A → ℤ} {balance : V → ℤ}

noncomputable instance : Fintype (IntegralBoxFlow tail head lower upper balance) :=
  by
    classical
    unfold IntegralBoxFlow IntBoxAssignment
    infer_instance

/-- The integer arc value stored by an integral box flow. -/
def value (g : IntegralBoxFlow tail head lower upper balance) (a : A) : ℤ :=
  g.1 a

theorem lower_le (g : IntegralBoxFlow tail head lower upper balance) (a : A) :
    lower a ≤ g.value a :=
  (g.1 a).2.1

theorem le_upper (g : IntegralBoxFlow tail head lower upper balance) (a : A) :
    g.value a ≤ upper a :=
  (g.1 a).2.2

theorem div_value (g : IntegralBoxFlow tail head lower upper balance) (v : V) :
    div tail head g.value v = balance v :=
  g.2 v

@[ext]
theorem ext
    {g h : IntegralBoxFlow tail head lower upper balance}
    (heq : ∀ a, g.value a = h.value a) : g = h := by
  apply Subtype.ext
  funext a
  apply Subtype.ext
  exact heq a

end IntegralBoxFlow

/-- A real flow in an integer coordinate box with an integral divergence
vector. -/
def RealBoxFlow (lower upper : A → ℤ) (balance : V → ℤ)
    (x : A → ℝ) : Prop :=
  (∀ a, (lower a : ℝ) ≤ x a ∧ x a ≤ (upper a : ℝ)) ∧
    ∀ v, div tail head x v = (balance v : ℝ)

/-- The floor/ceiling box around a nonnegative feasible real flow contains
an integral feasible flow. -/
theorem exists_integral_floor_ceil_flow
    {balance : V → ℤ} {x : A → ℝ}
    (hxnonneg : ∀ a, 0 ≤ x a)
    (hxdiv : ∀ v, div tail head x v = (balance v : ℝ))
    (hsum : ∑ v, balance v = 0) :
    ∃ g : A → ℤ,
      (∀ a, ⌊x a⌋ ≤ g a ∧ g a ≤ ⌈x a⌉) ∧
        ∀ v, div tail head g v = balance v := by
  classical
  have hbounds :
      ∀ a, 0 ≤ ⌊x a⌋ ∧ ⌊x a⌋ ≤ ⌈x a⌉ := by
    intro a
    constructor
    · exact Int.floor_nonneg.mpr (hxnonneg a)
    · exact_mod_cast (Int.floor_le (x a)).trans (Int.le_ceil (x a))
  have hcut : ∀ S : Finset V,
      (∑ v ∈ S, balance v) ≤
        (∑ a ∈ outCut tail head S, ⌈x a⌉) -
          ∑ a ∈ inCut tail head S, ⌊x a⌋ := by
    intro S
    have hout :
        (∑ a ∈ outCut tail head S, x a) ≤
          ∑ a ∈ outCut tail head S, (⌈x a⌉ : ℝ) := by
      exact Finset.sum_le_sum fun a _ => Int.le_ceil (x a)
    have hin :
        (∑ a ∈ inCut tail head S, (⌊x a⌋ : ℝ)) ≤
          ∑ a ∈ inCut tail head S, x a := by
      exact Finset.sum_le_sum fun a _ => Int.floor_le (x a)
    have hbalance :
        ((∑ v ∈ S, balance v : ℤ) : ℝ) =
          ∑ v ∈ S, div tail head x v := by
      rw [Int.cast_sum]
      apply Finset.sum_congr rfl
      intro v _
      rw [hxdiv v]
    have hreal :
        ((∑ v ∈ S, balance v : ℤ) : ℝ) ≤
          ((∑ a ∈ outCut tail head S, ⌈x a⌉ : ℤ) -
            ∑ a ∈ inCut tail head S, ⌊x a⌋ : ℤ) := by
      rw [hbalance, crossing_identity]
      push_cast
      exact sub_le_sub hout hin
    exact_mod_cast hreal
  exact boundedTransshipment_of_cut tail head
    (fun a => (hbounds a).2) hsum hcut

/-- Arcs whose current real value is not an integer. -/
noncomputable def nonIntegralArcs (x : A → ℝ) : Finset A :=
  Finset.univ.filter fun a => x a ≠ (⌊x a⌋ : ℝ)

/-- Number of nonintegral coordinates; this is the termination measure for
the ray decomposition. -/
noncomputable def nonIntegralCount (x : A → ℝ) : ℕ :=
  (nonIntegralArcs x).card

/-- Coordinates on which the real point and a selected integer point
differ. -/
noncomputable def rayActive (x : A → ℝ) (y : A → ℤ) : Finset A :=
  Finset.univ.filter fun a => x a ≠ (y a : ℝ)

/-- Distance parameter at which the ray from `y` through `x` reaches the
next floor or ceiling on coordinate `a`. This definition is used only on
active coordinates. -/
noncomputable def rayStep (x : A → ℝ) (y : A → ℤ) (a : A) : ℝ :=
  if (y a : ℝ) < x a then
    ((⌈x a⌉ : ℝ) - x a) / (x a - (y a : ℝ))
  else
    (x a - (⌊x a⌋ : ℝ)) / ((y a : ℝ) - x a)

/-- Extend from `x` in the direction away from the integer point `y`. -/
def rayPoint (x : A → ℝ) (y : A → ℤ) (stepSize : ℝ) (a : A) : ℝ :=
  x a + stepSize * (x a - (y a : ℝ))

omit [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A] in
theorem eq_cast_of_floor_eq
    {r : ℝ} {z : ℤ}
    (hr : r = (⌊r⌋ : ℝ))
    (hz : ⌊r⌋ ≤ z ∧ z ≤ ⌈r⌉) :
    r = (z : ℝ) := by
  have hceil : ⌈r⌉ = ⌊r⌋ := by
    calc
      ⌈r⌉ = ⌈(⌊r⌋ : ℝ)⌉ := congrArg Int.ceil hr
      _ = ⌊r⌋ := Int.ceil_intCast _
  have hz' : z = ⌊r⌋ := by omega
  rw [hz']
  exact hr

omit [Fintype V] [DecidableEq V] in
theorem rayActive_nonintegral
    {x : A → ℝ} {y : A → ℤ}
    (hy : ∀ a, ⌊x a⌋ ≤ y a ∧ y a ≤ ⌈x a⌉)
    {a : A} (ha : a ∈ rayActive x y) :
    a ∈ nonIntegralArcs x := by
  classical
  rw [rayActive, Finset.mem_filter] at ha
  rw [nonIntegralArcs, Finset.mem_filter]
  refine ⟨Finset.mem_univ a, ?_⟩
  intro hint
  exact ha.2 (eq_cast_of_floor_eq hint (hy a))

omit [Fintype V] [DecidableEq V] in
theorem rayStep_pos
    {x : A → ℝ} {y : A → ℤ}
    (hy : ∀ a, ⌊x a⌋ ≤ y a ∧ y a ≤ ⌈x a⌉)
    {a : A} (ha : a ∈ rayActive x y) :
    0 < rayStep x y a := by
  classical
  have hnonintmem := rayActive_nonintegral hy ha
  rw [nonIntegralArcs, Finset.mem_filter] at hnonintmem
  have hnonint := hnonintmem.2
  have hfloorlt : (⌊x a⌋ : ℝ) < x a :=
    lt_of_le_of_ne (Int.floor_le (x a)) hnonint.symm
  have hxceilne : x a ≠ (⌈x a⌉ : ℝ) := by
    intro h
    apply hnonint
    have hfloorceil : ⌊x a⌋ = ⌈x a⌉ := by
      calc
        ⌊x a⌋ = ⌊(⌈x a⌉ : ℝ)⌋ := congrArg Int.floor h
        _ = ⌈x a⌉ := Int.floor_intCast _
    calc
      x a = (⌈x a⌉ : ℝ) := h
      _ = (⌊x a⌋ : ℝ) := by rw [hfloorceil]
  have hxceil : x a < (⌈x a⌉ : ℝ) :=
    lt_of_le_of_ne (Int.le_ceil (x a)) hxceilne
  rw [rayStep]
  split_ifs with hyx
  · exact div_pos (sub_pos.mpr hxceil) (sub_pos.mpr hyx)
  · have hxy : x a < (y a : ℝ) := by
      have hne := (Finset.mem_filter.mp ha).2
      exact lt_of_le_of_ne (not_lt.mp hyx) hne
    exact div_pos (sub_pos.mpr hfloorlt) (sub_pos.mpr hxy)

omit [Fintype V] [DecidableEq A] in
theorem div_rayPoint
    (x : A → ℝ) (y : A → ℤ) (stepSize : ℝ) (v : V) :
    div tail head (rayPoint x y stepSize) v =
      div tail head x v +
        stepSize * (div tail head x v -
          div tail head (fun a => (y a : ℝ)) v) := by
  classical
  unfold rayPoint div
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_sub_distrib]
  ring

/-- If a feasible real point differs from a floor/ceiling-bounded integer
point, extending the ray away from that integer point reaches a new
feasible point with strictly fewer nonintegral coordinates. The original
point lies strictly between the integer point and the new point. -/
theorem exists_ray_extension
    {lower upper : A → ℤ} {balance : V → ℤ}
    {x : A → ℝ} {y : A → ℤ}
    (hx : RealBoxFlow tail head lower upper balance x)
    (hy : (∀ a, ⌊x a⌋ ≤ y a ∧ y a ≤ ⌈x a⌉) ∧
      ∀ v, div tail head y v = balance v)
    (hne : ∃ a, x a ≠ (y a : ℝ)) :
    ∃ z : A → ℝ, ∃ α : ℝ,
      0 < α ∧ α < 1 ∧
      RealBoxFlow tail head lower upper balance z ∧
      nonIntegralCount z < nonIntegralCount x ∧
      ∀ a, x a = α * (y a : ℝ) + (1 - α) * z a := by
  classical
  have hactive : (rayActive x y).Nonempty := by
    obtain ⟨a, ha⟩ := hne
    exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩⟩
  let stepSize : ℝ :=
    (rayActive x y).inf' hactive (rayStep x y)
  have hstepPos : 0 < stepSize := by
    apply (Finset.lt_inf'_iff hactive).mpr
    intro a ha
    exact rayStep_pos hy.1 ha
  let z : A → ℝ := rayPoint x y stepSize
  have hzLocal : ∀ a,
      (⌊x a⌋ : ℝ) ≤ z a ∧ z a ≤ (⌈x a⌉ : ℝ) := by
    intro a
    by_cases ha : a ∈ rayActive x y
    · have hle :
          stepSize ≤ rayStep x y a :=
        Finset.inf'_le (rayStep x y) ha
      have hnonintmem := rayActive_nonintegral hy.1 ha
      rw [nonIntegralArcs, Finset.mem_filter] at hnonintmem
      have hfloor : (⌊x a⌋ : ℝ) ≤ x a := Int.floor_le (x a)
      have hceil : x a ≤ (⌈x a⌉ : ℝ) := Int.le_ceil (x a)
      by_cases hyx : (y a : ℝ) < x a
      · have hden : 0 < x a - (y a : ℝ) := sub_pos.mpr hyx
        have hmul :
            stepSize * (x a - (y a : ℝ)) ≤
              (⌈x a⌉ : ℝ) - x a := by
          apply (le_div_iff₀ hden).mp
          simpa [rayStep, hyx] using hle
        dsimp [z, rayPoint]
        constructor <;> nlinarith
      · have hne' := (Finset.mem_filter.mp ha).2
        have hxy : x a < (y a : ℝ) :=
          lt_of_le_of_ne (not_lt.mp hyx) hne'
        have hden : 0 < (y a : ℝ) - x a := sub_pos.mpr hxy
        have hmul :
            stepSize * ((y a : ℝ) - x a) ≤
              x a - (⌊x a⌋ : ℝ) := by
          apply (le_div_iff₀ hden).mp
          simpa [rayStep, hyx] using hle
        dsimp [z, rayPoint]
        constructor <;> nlinarith
    · have heq : x a = (y a : ℝ) := by
        simpa [rayActive] using ha
      simp [z, rayPoint, heq, Int.floor_le, Int.le_ceil]
  have hzBox : ∀ a,
      (lower a : ℝ) ≤ z a ∧ z a ≤ (upper a : ℝ) := by
    intro a
    have hlowerFloor : lower a ≤ ⌊x a⌋ :=
      Int.le_floor.mpr (hx.1 a).1
    have hceilUpper : ⌈x a⌉ ≤ upper a :=
      Int.ceil_le.mpr (hx.1 a).2
    constructor
    · exact (Int.cast_le.mpr hlowerFloor).trans (hzLocal a).1
    · exact (hzLocal a).2.trans (Int.cast_le.mpr hceilUpper)
  have hzDiv : ∀ v, div tail head z v = (balance v : ℝ) := by
    intro v
    dsimp [z]
    rw [div_rayPoint, hx.2 v]
    rw [div_intCast, hy.2 v]
    ring
  have hzFeasible :
      RealBoxFlow tail head lower upper balance z :=
    ⟨hzBox, hzDiv⟩
  obtain ⟨hit, hhitActive, hhit⟩ :=
    Finset.exists_mem_eq_inf' hactive (rayStep x y)
  have hhitInteger :
      z hit = (⌈x hit⌉ : ℝ) ∨ z hit = (⌊x hit⌋ : ℝ) := by
    by_cases hyx : (y hit : ℝ) < x hit
    · left
      have hden : x hit - (y hit : ℝ) ≠ 0 :=
        ne_of_gt (sub_pos.mpr hyx)
      dsimp [z, rayPoint, stepSize]
      rw [hhit, rayStep, if_pos hyx]
      field_simp
      ring
    · right
      have hne' := (Finset.mem_filter.mp hhitActive).2
      have hxy : x hit < (y hit : ℝ) :=
        lt_of_le_of_ne (not_lt.mp hyx) hne'
      have hden : (y hit : ℝ) - x hit ≠ 0 :=
        ne_of_gt (sub_pos.mpr hxy)
      dsimp [z, rayPoint, stepSize]
      rw [hhit, rayStep, if_neg hyx]
      field_simp
      ring
  have hsubset :
      nonIntegralArcs z ⊆ nonIntegralArcs x := by
    intro a ha
    rw [nonIntegralArcs, Finset.mem_filter] at ha ⊢
    refine ⟨Finset.mem_univ a, ?_⟩
    intro hxIntegral
    have hxy : x a = (y a : ℝ) :=
      eq_cast_of_floor_eq hxIntegral (hy.1 a)
    have hzx : z a = x a := by
      simp [z, rayPoint, hxy]
    apply ha.2
    rw [hzx, hxIntegral, Int.floor_intCast]
  have hhitOld : hit ∈ nonIntegralArcs x :=
    rayActive_nonintegral hy.1 hhitActive
  have hhitNew : hit ∉ nonIntegralArcs z := by
    rw [nonIntegralArcs, Finset.mem_filter]
    push_neg
    intro _
    rcases hhitInteger with h | h
    · rw [h, Int.floor_intCast]
    · rw [h, Int.floor_intCast]
  have hproper :
      nonIntegralArcs z ⊂ nonIntegralArcs x := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨hsubset, ?_⟩
    intro heq
    apply hhitNew
    rw [heq]
    exact hhitOld
  have hcount :
      nonIntegralCount z < nonIntegralCount x :=
    Finset.card_lt_card hproper
  let α : ℝ := stepSize / (1 + stepSize)
  have hdenPos : 0 < 1 + stepSize := by linarith
  have hαPos : 0 < α := div_pos hstepPos hdenPos
  have hαLt : α < 1 := by
    rw [div_lt_one hdenPos]
    linarith
  have hbary : ∀ a,
      x a = α * (y a : ℝ) + (1 - α) * z a := by
    intro a
    dsimp [α, z, rayPoint]
    field_simp [ne_of_gt hdenPos]
    ring
  exact ⟨z, α, hαPos, hαLt, hzFeasible, hcount, hbary⟩

/-- Every nonnegative real flow with integral divergence is the
coordinatewise barycenter of integer flows in the same integer box. This
is the self-contained network-matrix integrality theorem used in E03. -/
theorem realBoxFlow_convex_decomposition
    {lower upper : A → ℤ} {balance : V → ℤ} {x : A → ℝ}
    (hlower : ∀ a, 0 ≤ lower a)
    (hsum : ∑ v, balance v = 0)
    (hx : RealBoxFlow tail head lower upper balance x) :
    ∃ p : FiniteProbability
        (IntegralBoxFlow tail head lower upper balance),
      FiniteProbability.IsBarycenter p
        (fun g a => (g.value a : ℝ)) x := by
  classical
  induction hn : nonIntegralCount x using Nat.strong_induction_on
      generalizing x with
  | h n ih =>
      have hxnonneg : ∀ a, 0 ≤ x a := by
        intro a
        have hlowerReal : (0 : ℝ) ≤ (lower a : ℝ) := by
          exact_mod_cast hlower a
        exact hlowerReal.trans (hx.1 a).1
      obtain ⟨g, hgBounds, hgDiv⟩ :=
        exists_integral_floor_ceil_flow tail head hxnonneg hx.2 hsum
      have hgGlobal : ∀ a, lower a ≤ g a ∧ g a ≤ upper a := by
        intro a
        have hlowerFloor : lower a ≤ ⌊x a⌋ :=
          Int.le_floor.mpr (hx.1 a).1
        have hceilUpper : ⌈x a⌉ ≤ upper a :=
          Int.ceil_le.mpr (hx.1 a).2
        exact ⟨hlowerFloor.trans (hgBounds a).1,
          (hgBounds a).2.trans hceilUpper⟩
      let assignment : IntBoxAssignment lower upper :=
        fun a => ⟨g a, hgGlobal a⟩
      let integerPoint :
          IntegralBoxFlow tail head lower upper balance :=
        ⟨assignment, by
          intro v
          exact hgDiv v⟩
      by_cases hdiff : ∃ a, x a ≠ (g a : ℝ)
      · obtain ⟨z, α, hαPos, hαLt, hz, hcount, hbary⟩ :=
          exists_ray_extension tail head hx
            ⟨hgBounds, hgDiv⟩ hdiff
        have hcount' : nonIntegralCount z < n := by
          simpa [hn] using hcount
        obtain ⟨pz, hpz⟩ :=
          ih (nonIntegralCount z) hcount' hz rfl
        have hαNonneg : 0 ≤ α := hαPos.le
        have hαLe : α ≤ 1 := hαLt.le
        let pointMass :
            FiniteProbability
              (IntegralBoxFlow tail head lower upper balance) :=
          FiniteProbability.pure integerPoint
        let p :=
          FiniteProbability.mix α hαNonneg hαLe pointMass pz
        refine ⟨p, ?_⟩
        intro a
        rw [FiniteProbability.expectation_mix]
        rw [FiniteProbability.pure_expectation]
        rw [hpz a]
        change
          α * (g a : ℝ) + (1 - α) * z a = x a
        exact (hbary a).symm
      · have hsame : ∀ a, x a = (g a : ℝ) := by
          intro a
          by_contra ha
          exact hdiff ⟨a, ha⟩
        let p :
            FiniteProbability
              (IntegralBoxFlow tail head lower upper balance) :=
          FiniteProbability.pure integerPoint
        refine ⟨p, ?_⟩
        intro a
        rw [FiniteProbability.pure_expectation]
        change (g a : ℝ) = x a
        exact (hsame a).symm

/-- Morell--Skutella Theorem 1, in exact aggregate-flow form: a
nonnegative real flow with integral divergence is a convex combination of
integer flows between its coordinatewise floor and ceiling. -/
theorem floorCeilFlow_convex_decomposition
    {balance : V → ℤ} {x : A → ℝ}
    (hxnonneg : ∀ a, 0 ≤ x a)
    (hxdiv : ∀ v, div tail head x v = (balance v : ℝ))
    (hsum : ∑ v, balance v = 0) :
    ∃ p : FiniteProbability
        (IntegralBoxFlow tail head
          (fun a => ⌊x a⌋) (fun a => ⌈x a⌉) balance),
      FiniteProbability.IsBarycenter p
        (fun g a => (g.value a : ℝ)) x := by
  apply realBoxFlow_convex_decomposition tail head
  · intro a
    exact Int.floor_nonneg.mpr (hxnonneg a)
  · exact hsum
  · constructor
    · intro a
      exact ⟨Int.floor_le (x a), Int.le_ceil (x a)⟩
    · exact hxdiv

/-- Every integer point in a floor/ceiling box differs strictly by less
than one in each coordinate. -/
theorem IntegralBoxFlow.floorCeil_error_lt_one
    {balance : V → ℤ} {x : A → ℝ}
    (g : IntegralBoxFlow tail head
      (fun a => ⌊x a⌋) (fun a => ⌈x a⌉) balance)
    (a : A) :
    |(g.value a : ℝ) - x a| < 1 := by
  rw [abs_lt]
  constructor
  · have hxFloor := Int.lt_floor_add_one (x a)
    have hfloorG : (⌊x a⌋ : ℝ) ≤ (g.value a : ℝ) := by
      exact_mod_cast g.lower_le a
    linarith
  · have hceilX := Int.ceil_lt_add_one (x a)
    have hgCeil : (g.value a : ℝ) ≤ (⌈x a⌉ : ℝ) := by
      exact_mod_cast g.le_upper a
    linarith

end Msverify

/-
# T3Reduction.lean — Stage 3 / K14--K15

The native T3 relaxation and integer system are encoded with every displayed
row.  The fractional witness is constructed from the fixed commodity
decomposition.  An integral unit flow on the ranked DAG is proved to be
exactly one stored path before the one-way reduction is applied.

Nothing in this file assumes universal integer feasibility.  In particular,
`T3NoGapAt` is a predicate, and the final universal implication takes it as
an explicit hypothesis.
-/
import Msverify.K3.Core.DamageAndLowerSide
import Msverify.Shared.IntegralPathDecomposition

namespace Msverify

variable {V A : Type*} [Fintype V] [Fintype A]
variable [DecidableEq V] [DecidableEq A]
variable {tail head : A → V}
variable {I : K3Instance tail head}

/-- The real relaxation of the native T3 system, including every row from
D7.1. -/
structure T3FractionalSolution
    (X : K3FractionalFlow tail head I) where
  carrier : A → ℝ
  first : A → ℝ
  second : A → ℝ
  third : A → ℝ
  carrier_nonneg : ∀ a, 0 ≤ carrier a
  carrier_div : ∀ v,
    div tail head carrier v = (lowerSupply tail head I v : ℝ)
  first_unit :
    RealSTFlow tail head I.source (I.terminal 0) 1 first
  second_unit :
    RealSTFlow tail head I.source (I.terminal 1) 1 second
  third_unit :
    RealSTFlow tail head I.source (I.terminal 2) 1 third
  lower_row : ∀ a,
    X.roundedAggregate a + X.lowerWindow a - I.c ≤
      I.c * carrier a + I.e3 * third a
  domination_row : ∀ a, first a + second a ≤ carrier a
  full_value_row : ∀ a,
    carrier a - first a - second a ≤ (I.q : ℝ) - 1
  first_second_row : ∀ a,
    X.aggregate a < I.d2 → first a + second a ≤ 1
  first_third_row : ∀ a,
    X.aggregate a < I.d3 → first a + third a ≤ 1
  second_third_row : ∀ a,
    X.aggregate a < I.d2 + I.d3 - I.d1 →
      second a + third a ≤ 1
  triple_row : ∀ a,
    X.aggregate a < I.d2 + I.d3 →
      first a + second a + third a ≤ 2

/-- The integral native T3 system.  The three labelled unit objects are
integer flows rather than paths; ranked-DAG exactness is proved below. -/
structure T3IntegerSolution
    (X : K3FractionalFlow tail head I) where
  carrier : A → ℤ
  first : A → ℤ
  second : A → ℤ
  third : A → ℤ
  carrier_nonneg : ∀ a, 0 ≤ carrier a
  carrier_div : ∀ v,
    div tail head carrier v = lowerSupply tail head I v
  first_nonneg : ∀ a, 0 ≤ first a
  first_div : ∀ v,
    div tail head first v =
      endpointBalance I.source (I.terminal 0) 1 v
  second_nonneg : ∀ a, 0 ≤ second a
  second_div : ∀ v,
    div tail head second v =
      endpointBalance I.source (I.terminal 1) 1 v
  third_nonneg : ∀ a, 0 ≤ third a
  third_div : ∀ v,
    div tail head third v =
      endpointBalance I.source (I.terminal 2) 1 v
  lower_row : ∀ a,
    X.roundedAggregate a + X.lowerWindow a - I.c ≤
      I.c * (carrier a : ℝ) + I.e3 * (third a : ℝ)
  domination_row : ∀ a, first a + second a ≤ carrier a
  full_value_row : ∀ a,
    carrier a - first a - second a ≤ I.q - 1
  first_second_row : ∀ a,
    X.aggregate a < I.d2 → first a + second a ≤ 1
  first_third_row : ∀ a,
    X.aggregate a < I.d3 → first a + third a ≤ 1
  second_third_row : ∀ a,
    X.aggregate a < I.d2 + I.d3 - I.d1 →
      second a + third a ≤ 1
  triple_row : ∀ a,
    X.aggregate a < I.d2 + I.d3 →
      first a + second a + third a ≤ 2

/-- The prescribed fractional carrier `q p₁ + p₂`. -/
noncomputable def fractionalT3Carrier
    (X : K3FractionalFlow tail head I) (a : A) : ℝ :=
  (I.q : ℝ) * X.normalized 0 a + X.normalized 1 a

omit [Fintype V] in
theorem K3FractionalFlow.aggregate_eq_normalized_three
    (X : K3FractionalFlow tail head I) (a : A) :
    X.aggregate a =
      I.d1 * X.normalized 0 a +
        I.d2 * X.normalized 1 a +
        I.d3 * X.normalized 2 a := by
  unfold K3FractionalFlow.aggregate
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [Fin.sum_univ_zero, add_zero]
  change
    X.commodity 0 a + (X.commodity 1 a + X.commodity 2 a) =
      I.d1 * X.normalized 0 a +
        I.d2 * X.normalized 1 a +
        I.d3 * X.normalized 2 a
  rw [X.commodity_eq_demand_mul_normalized 0 a,
    X.commodity_eq_demand_mul_normalized 1 a,
    X.commodity_eq_demand_mul_normalized 2 a]
  simp only [K3Instance.d1, K3Instance.d2, K3Instance.d3]
  ring

theorem fractionalT3Carrier_nonneg
    (X : K3FractionalFlow tail head I) (a : A) :
    0 ≤ fractionalT3Carrier X a := by
  unfold fractionalT3Carrier
  have hq : (0 : ℝ) ≤ (I.q : ℝ) := by
    have hqz : (0 : ℤ) ≤ I.q := by
      have hqone := I.one_le_q
      omega
    exact_mod_cast hqz
  exact add_nonneg
    (mul_nonneg hq (X.normalized_nonneg 0 a))
    (X.normalized_nonneg 1 a)

theorem fractionalT3Carrier_div
    (X : K3FractionalFlow tail head I) (v : V) :
    div tail head (fractionalT3Carrier X) v =
      (lowerSupply tail head I v : ℝ) := by
  have hfirst := X.div_normalized 0 v
  have hsecond := X.div_normalized 1 v
  calc
    div tail head (fractionalT3Carrier X) v =
        (I.q : ℝ) * div tail head (X.normalized 0) v +
          div tail head (X.normalized 1) v := by
      unfold fractionalT3Carrier div
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      ring
    _ = (I.q : ℝ) *
          realEndpointBalance I.source (I.terminal 0) 1 v +
        realEndpointBalance I.source (I.terminal 1) 1 v := by
      rw [hfirst, hsecond]
    _ = (lowerSupply tail head I v : ℝ) := by
      unfold lowerSupply realEndpointBalance
      split_ifs <;> push_cast <;> ring

omit [Fintype V] in
theorem fractionalT3Carrier_rounded_identity
    (X : K3FractionalFlow tail head I) (a : A) :
    I.c * fractionalT3Carrier X a +
        I.e3 * X.normalized 2 a =
      X.roundedAggregate a := by
  unfold fractionalT3Carrier K3FractionalFlow.roundedAggregate
    K3Instance.e1 K3Instance.c K3Instance.e3 K3Instance.d3
  rw [← X.commodity_eq_demand_mul_normalized 2 a]
  ring

/-- Ordered-weight minimization used by the native triple row. -/
theorem ordered_three_weight_minimum
    {d1 d2 d3 p1 p2 p3 : ℝ}
    (hd3 : 0 ≤ d3) (hd32 : d3 ≤ d2) (hd21 : d2 ≤ d1)
    (hp1 : 0 ≤ p1) (hp2 : 0 ≤ p2) (hp3 : 0 ≤ p3)
    (hp3one : p3 ≤ 1)
    (hsum : 2 ≤ p1 + p2 + p3) :
    d2 + d3 ≤ d1 * p1 + d2 * p2 + d3 * p3 := by
  have h12 : 0 ≤ p1 + p2 - 1 := by linarith
  have hterm1 : 0 ≤ (d1 - d2) * p1 :=
    mul_nonneg (sub_nonneg.mpr hd21) hp1
  have hterm2 : 0 ≤ (d2 - d3) * (p1 + p2 - 1) :=
    mul_nonneg (sub_nonneg.mpr hd32) h12
  have hterm3 : 0 ≤ d3 * (p1 + p2 + p3 - 2) :=
    mul_nonneg hd3 (sub_nonneg.mpr hsum)
  nlinarith

/-- **K14 / W.**  The prescribed normalized point satisfies every row of
the native T3 LP relaxation.  The open-regime premise records the canonical
scope; the algebra in fact also proves the boundary case. -/
theorem exists_fractionalT3Solution
    (X : K3FractionalFlow tail head I)
    (hdec : ∀ i,
      PathDecomposition tail head I.source (I.terminal i)
        (I.demand i) (X.commodity i))
    (_hopen : I.OpenRegime) :
    Nonempty (T3FractionalSolution X) := by
  let n := fractionalT3Carrier X
  let p1 := X.normalized 0
  let p2 := X.normalized 1
  let p3 := X.normalized 2
  refine ⟨{
    carrier := n
    first := p1
    second := p2
    third := p3
    carrier_nonneg := fractionalT3Carrier_nonneg X
    carrier_div := fractionalT3Carrier_div X
    first_unit := ?_
    second_unit := ?_
    third_unit := ?_
    lower_row := ?_
    domination_row := ?_
    full_value_row := ?_
    first_second_row := ?_
    first_third_row := ?_
    second_third_row := ?_
    triple_row := ?_ }⟩
  · exact ⟨X.normalized_nonneg 0, X.div_normalized 0⟩
  · exact ⟨X.normalized_nonneg 1, X.div_normalized 1⟩
  · exact ⟨X.normalized_nonneg 2, X.div_normalized 2⟩
  · intro a
    have hid := fractionalT3Carrier_rounded_identity X a
    have hlower :=
      (k3_window_certificate X hdec).lower_bounds a
    have hlowerC : X.lowerWindow a ≤ I.c := by
      exact hlower.2.2.trans
        (le_of_lt (I.rho2_lt_e3.trans_le I.e3_le_e2))
    dsimp [n, p3]
    linarith
  · intro a
    simp only [n, p1, p2, fractionalT3Carrier]
    have hq : (1 : ℝ) ≤ (I.q : ℝ) := by exact_mod_cast I.one_le_q
    have hp1 := X.normalized_nonneg 0 a
    nlinarith
  · intro a
    simp only [n, p1, p2, fractionalT3Carrier]
    have hq : (1 : ℝ) ≤ (I.q : ℝ) := by exact_mod_cast I.one_le_q
    have hp1 := X.normalized_nonneg 0 a
    have hp1one := X.normalized_le_one hdec 0 a
    have hprod : 0 ≤ ((I.q : ℝ) - 1) * (1 - X.normalized 0 a) :=
      mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr hp1one)
    nlinarith
  · intro a hload
    dsimp [p1, p2]
    have htotal := X.aggregate_eq_normalized_three a
    have hp1 := X.normalized_nonneg 0 a
    have hp2 := X.normalized_nonneg 1 a
    have hp3 := X.normalized_nonneg 2 a
    have h12 : 0 ≤ (I.d1 - I.d2) * X.normalized 0 a :=
      mul_nonneg (sub_nonneg.mpr I.d2_le_d1) hp1
    have h3 : 0 ≤ I.d3 * X.normalized 2 a :=
      mul_nonneg I.d3_pos.le hp3
    nlinarith [I.d2_pos]
  · intro a hload
    dsimp [p1, p3]
    have htotal := X.aggregate_eq_normalized_three a
    have hp1 := X.normalized_nonneg 0 a
    have hp2 := X.normalized_nonneg 1 a
    have hp3 := X.normalized_nonneg 2 a
    have h1 : 0 ≤ (I.d1 - I.d3) * X.normalized 0 a :=
      mul_nonneg (sub_nonneg.mpr (I.d3_le_d2.trans I.d2_le_d1)) hp1
    have h2 : 0 ≤ (I.d2 - I.d3) * X.normalized 1 a :=
      mul_nonneg (sub_nonneg.mpr I.d3_le_d2) hp2
    nlinarith [I.d3_pos]
  · intro a hload
    dsimp [p2, p3]
    have htotal := X.aggregate_eq_normalized_three a
    have hp1 := X.normalized_nonneg 0 a
    have hp2 := X.normalized_nonneg 1 a
    have hp3 := X.normalized_nonneg 2 a
    have h1 : 0 ≤ I.d1 * X.normalized 0 a :=
      mul_nonneg I.d1_pos.le hp1
    have h2 : 0 ≤ (I.d2 - I.d3) * X.normalized 1 a :=
      mul_nonneg (sub_nonneg.mpr I.d3_le_d2) hp2
    nlinarith [I.d3_pos, I.d2_le_d1]
  · intro a hload
    dsimp [p1, p2, p3]
    have htotal := X.aggregate_eq_normalized_three a
    have hp1 := X.normalized_nonneg 0 a
    have hp2 := X.normalized_nonneg 1 a
    have hp3 := X.normalized_nonneg 2 a
    have hp3one := X.normalized_le_one hdec 2 a
    by_contra hnot
    have hsum :
        2 ≤ X.normalized 0 a + X.normalized 1 a +
          X.normalized 2 a := by linarith
    have hminimum :=
      ordered_three_weight_minimum I.d3_pos.le I.d3_le_d2 I.d2_le_d1
        hp1 hp2 hp3 hp3one hsum
    linarith

/-- Turn three explicitly labelled paths into a routing on `Fin 3`. -/
def routingOfThreePaths
    (Q : DirectedPath tail head I.source (I.terminal 0))
    (R : DirectedPath tail head I.source (I.terminal 1))
    (P : DirectedPath tail head I.source (I.terminal 2)) :
    Routing tail head I.source I.terminal :=
  Fin.cases Q (Fin.cases R (Fin.cases P (fun i => Fin.elim0 i)))

@[simp] theorem routingOfThreePaths_zero
    (Q : DirectedPath tail head I.source (I.terminal 0))
    (R : DirectedPath tail head I.source (I.terminal 1))
    (P : DirectedPath tail head I.source (I.terminal 2)) :
    routingOfThreePaths Q R P 0 = Q := rfl

@[simp] theorem routingOfThreePaths_one
    (Q : DirectedPath tail head I.source (I.terminal 0))
    (R : DirectedPath tail head I.source (I.terminal 1))
    (P : DirectedPath tail head I.source (I.terminal 2)) :
    routingOfThreePaths Q R P 1 = R := rfl

@[simp] theorem routingOfThreePaths_two
    (Q : DirectedPath tail head I.source (I.terminal 0))
    (R : DirectedPath tail head I.source (I.terminal 1))
    (P : DirectedPath tail head I.source (I.terminal 2)) :
    routingOfThreePaths Q R P 2 = P := rfl

theorem routingLoad_routingOfThreePaths
    (Q : DirectedPath tail head I.source (I.terminal 0))
    (R : DirectedPath tail head I.source (I.terminal 1))
    (P : DirectedPath tail head I.source (I.terminal 2))
    (a : A) :
    routingLoad tail head I.demand (routingOfThreePaths Q R P) a =
      threePathLoad I Q R P a := by
  unfold routingLoad threePathLoad
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [Fin.sum_univ_zero, add_zero]
  change
    I.demand 0 * ((routingOfThreePaths Q R P 0).flow a : ℝ) +
        (I.demand 1 * ((routingOfThreePaths Q R P 1).flow a : ℝ) +
          I.demand 2 * ((routingOfThreePaths Q R P 2).flow a : ℝ)) =
      I.demand 0 * (Q.flow a : ℝ) +
        I.demand 1 * (R.flow a : ℝ) +
        I.demand 2 * (P.flow a : ℝ)
  rw [routingOfThreePaths_zero, routingOfThreePaths_one,
    routingOfThreePaths_two]
  ring

/-- Every integral T3 solution supplies exact labelled paths satisfying the
lower row and all four damage thresholds. -/
theorem T3IntegerSolution.paths_and_thresholds
    {X : K3FractionalFlow tail head I}
    (S : T3IntegerSolution X) :
    ∃ Q : DirectedPath tail head I.source (I.terminal 0),
      ∃ R : DirectedPath tail head I.source (I.terminal 1),
        ∃ P : DirectedPath tail head I.source (I.terminal 2),
          (∀ a, S.first a = Q.flow a) ∧
          (∀ a, S.second a = R.flow a) ∧
          (∀ a, S.third a = P.flow a) ∧
          (∀ a, Q.flow a + R.flow a ≤ S.carrier a) ∧
          (∀ a,
            X.roundedAggregate a + X.lowerWindow a - I.c ≤
              I.c * (S.carrier a : ℝ) +
                I.e3 * (P.flow a : ℝ)) ∧
          DamageThresholds X Q R P := by
  obtain ⟨Q, hQ⟩ :=
    exists_directedPath_eq_integerUnitFlow tail head
      (I.terminal_ne_source 0) I.dag S.first
      S.first_nonneg S.first_div
  obtain ⟨R, hR⟩ :=
    exists_directedPath_eq_integerUnitFlow tail head
      (I.terminal_ne_source 1) I.dag S.second
      S.second_nonneg S.second_div
  obtain ⟨P, hP⟩ :=
    exists_directedPath_eq_integerUnitFlow tail head
      (I.terminal_ne_source 2) I.dag S.third
      S.third_nonneg S.third_div
  refine ⟨Q, R, P, hQ, hR, hP, ?_, ?_, ?_⟩
  · intro a
    rw [← hQ a, ← hR a]
    exact S.domination_row a
  · intro a
    rw [← hP a]
    exact S.lower_row a
  · intro a
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hQa hRa _hPa
      by_contra hnot
      have hcap := S.first_second_row a (lt_of_not_ge hnot)
      rw [hQ a, hR a, hQa, hRa] at hcap
      omega
    · intro hQa _hRa hPa
      by_contra hnot
      have hcap := S.first_third_row a (lt_of_not_ge hnot)
      rw [hQ a, hP a, hQa, hPa] at hcap
      omega
    · intro _hQa hRa hPa
      by_contra hnot
      have hcap := S.second_third_row a (lt_of_not_ge hnot)
      rw [hR a, hP a, hRa, hPa] at hcap
      omega
    · intro hQa hRa hPa
      by_contra hnot
      have hcap := S.triple_row a (lt_of_not_ge hnot)
      rw [hQ a, hR a, hP a, hQa, hRa, hPa] at hcap
      omega

/-- **K15 / RED, instance form.**  Integral native T3 feasibility implies
an unsplittable routing within `d₁` on every arc.  This is one-way. -/
theorem finalGood_of_integerT3Solution
    (X : K3FractionalFlow tail head I)
    (hdec : ∀ i,
      PathDecomposition tail head I.source (I.terminal i)
        (I.demand i) (X.commodity i))
    (S : T3IntegerSolution X) :
    ∃ route : Routing tail head I.source I.terminal,
      FinalGood tail head X route := by
  obtain ⟨Q, R, P, _hQ, _hR, _hP, hdom, hlower, hthreshold⟩ :=
    S.paths_and_thresholds
  have hlowerSafe :=
    lowerSide_theorem X hdec S.carrier S.carrier_nonneg S.carrier_div
      Q R P hdom hlower
  have hgood :=
    raw_sufficiency X Q R P hlowerSafe hthreshold
  let route := routingOfThreePaths Q R P
  refine ⟨route, ?_⟩
  intro a
  rw [routingLoad_routingOfThreePaths]
  exact hgood a

/-- Per-instance native no-gap property.  It is deliberately a definition,
not an axiom or a theorem. -/
def T3NoGapAt (X : K3FractionalFlow tail head I) : Prop :=
  Nonempty (T3FractionalSolution X) →
    Nonempty (T3IntegerSolution X)

/-- K14 plus a per-instance no-gap hypothesis gives integer feasibility. -/
theorem integerT3Solution_of_noGap
    (X : K3FractionalFlow tail head I)
    (hdec : ∀ i,
      PathDecomposition tail head I.source (I.terminal i)
        (I.demand i) (X.commodity i))
    (hopen : I.OpenRegime)
    (hnoGap : T3NoGapAt X) :
    Nonempty (T3IntegerSolution X) :=
  hnoGap (exists_fractionalT3Solution X hdec hopen)

/-- **K15 / RED, no-gap form.**  Native no-gap is a sufficient route to
the `k=3` conclusion for the given flow.  No converse is claimed. -/
theorem finalGood_of_T3NoGap
    (X : K3FractionalFlow tail head I)
    (hdec : ∀ i,
      PathDecomposition tail head I.source (I.terminal i)
        (I.demand i) (X.commodity i))
    (hopen : I.OpenRegime)
    (hnoGap : T3NoGapAt X) :
    ∃ route : Routing tail head I.source I.terminal,
      FinalGood tail head X route := by
  obtain ⟨S⟩ := integerT3Solution_of_noGap X hdec hopen hnoGap
  exact finalGood_of_integerT3Solution X hdec S

end Msverify

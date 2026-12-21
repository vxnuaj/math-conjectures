/-
# FractionalProjection.lean — scalar window facts for the open Q2 projection

This file proves pointwise consequences of the literal `q = 1` lower
window and a pairwise path-decomposition consequence for deficient arcs.
It does not prove fractional labelled feasibility, integral projection,
one original positive-weight blue route through every deficient arc, or Q2-09.
-/
import Msverify.Foundations.WindowAlgebra
import Msverify.K3.Core.ChainLemma
import Msverify.K3.Q1.GraphAlgebra

namespace Msverify.K3.Q2.FractionalProjection

open Msverify.FoundationWindow

variable {c rho1 rho2 p1 p2 x3 : ℝ}

/-- The literal lower window gives an asymmetric deficit estimate before
replacing `rho2` by `rho1`.  This is strictly stronger than the symmetric
blue-excess row when `rho2 < rho1`.

No graph, cut, or carrier-existence hypothesis is used here. -/
theorem lowerCount_deficit_lt_rawLower
    (hc : 0 < c)
    (hrho1 : 0 ≤ rho1) (hrho2 : 0 ≤ rho2)
    (hp1 : 0 ≤ p1) (hp1' : p1 ≤ 1)
    (hp2 : 0 ≤ p2)
    (hx3 : 0 ≤ x3)
    (hdeficit :
      rounded 1 c p1 p2 x3 <
        c * (lowerCount 1 c rho1 rho2 p1 p2 x3 : ℝ)) :
    c * (lowerCount 1 c rho1 rho2 p1 p2 x3 : ℝ) -
        rounded 1 c p1 p2 x3 <
      rho2 * p2 - rho1 * (1 - p1) := by
  have hrounded : 0 ≤ rounded 1 c p1 p2 x3 := by
    unfold rounded
    norm_num
    exact add_nonneg
      (add_nonneg (mul_nonneg hc.le hp1) (mul_nonneg hc.le hp2))
      hx3
  have hcountPos :
      0 < (lowerCount 1 c rho1 rho2 p1 p2 x3 : ℝ) := by
    nlinarith
  have hcountNe : lowerCount 1 c rho1 rho2 p1 p2 x3 ≠ 0 := by
    intro hzero
    rw [hzero] at hcountPos
    norm_num at hcountPos
  have hsupport := lowerCount_support_bounds
    hrho1 hrho2 hp1 hp1' hp2 hc hcountNe
  have hwindow :
      c * (lowerCount 1 c rho1 rho2 p1 p2 x3 : ℝ) <
        rounded 1 c p1 p2 x3 + lower rho1 rho2 p1 p2 := by
    have hmul := (lt_div_iff₀ hc).mp hsupport.1
    nlinarith
  have hlowerPos : 0 < lower rho1 rho2 p1 p2 := by
    linarith
  have hraw : 0 < rho2 * p2 - rho1 * (1 - p1) := by
    by_contra hnot
    have hnonpos : rho2 * p2 - rho1 * (1 - p1) ≤ 0 :=
      le_of_not_gt hnot
    rw [lower, max_eq_right hnonpos] at hlowerPos
    linarith
  rw [lower, max_eq_left hraw.le] at hwindow
  linarith

/-- If the rounded normalized carrier mass lies strictly below the integer
lower count, then the missing mass is strictly dominated by the overlap of
the first two normalized commodities.

The conclusion is the exact scalar row used by the fractional-projection
falsifier.  No graph, cut, or carrier-existence hypothesis is used here. -/
theorem lowerCount_deficit_lt_rho1_blueExcess
    (hc : 0 < c)
    (hrho1 : 0 ≤ rho1) (hrho2 : 0 ≤ rho2)
    (hrho21 : rho2 ≤ rho1)
    (hp1 : 0 ≤ p1) (hp1' : p1 ≤ 1)
    (hp2 : 0 ≤ p2)
    (hx3 : 0 ≤ x3)
    (hdeficit :
      rounded 1 c p1 p2 x3 <
        c * (lowerCount 1 c rho1 rho2 p1 p2 x3 : ℝ)) :
    c * (lowerCount 1 c rho1 rho2 p1 p2 x3 : ℝ) -
        rounded 1 c p1 p2 x3 <
      rho1 * (p1 + p2 - 1) := by
  have hrounded : 0 ≤ rounded 1 c p1 p2 x3 := by
    unfold rounded
    norm_num
    exact add_nonneg
      (add_nonneg (mul_nonneg hc.le hp1) (mul_nonneg hc.le hp2))
      hx3
  have hcountPos :
      0 < (lowerCount 1 c rho1 rho2 p1 p2 x3 : ℝ) := by
    nlinarith
  have hcountNe : lowerCount 1 c rho1 rho2 p1 p2 x3 ≠ 0 := by
    intro hzero
    rw [hzero] at hcountPos
    norm_num at hcountPos
  have hsupport := lowerCount_support_bounds
    hrho1 hrho2 hp1 hp1' hp2 hc hcountNe
  have hwindow :
      c * (lowerCount 1 c rho1 rho2 p1 p2 x3 : ℝ) <
        rounded 1 c p1 p2 x3 + lower rho1 rho2 p1 p2 := by
    have hmul := (lt_div_iff₀ hc).mp hsupport.1
    nlinarith
  have hlowerPos : 0 < lower rho1 rho2 p1 p2 := by
    linarith
  have hraw : 0 < rho2 * p2 - rho1 * (1 - p1) := by
    by_contra hnot
    have hnonpos : rho2 * p2 - rho1 * (1 - p1) ≤ 0 :=
      le_of_not_gt hnot
    rw [lower, max_eq_right hnonpos] at hlowerPos
    linarith
  have hrhoMul : rho2 * p2 ≤ rho1 * p2 :=
    mul_le_mul_of_nonneg_right hrho21 hp2
  rw [lower, max_eq_left hraw.le] at hwindow
  nlinarith

/-- Under the normalized upper bounds, the same strict deficit is smaller
than each blue component separately.  In particular, a deficient arc has
positive support in both normalized blue commodities. -/
theorem lowerCount_deficit_lt_each_blue_component
    (hc : 0 < c)
    (hrho1 : 0 ≤ rho1) (hrho2 : 0 ≤ rho2)
    (hrho21 : rho2 ≤ rho1)
    (hp1 : 0 ≤ p1) (hp1' : p1 ≤ 1)
    (hp2 : 0 ≤ p2) (hp2' : p2 ≤ 1)
    (hx3 : 0 ≤ x3)
    (hdeficit :
      rounded 1 c p1 p2 x3 <
        c * (lowerCount 1 c rho1 rho2 p1 p2 x3 : ℝ)) :
    c * (lowerCount 1 c rho1 rho2 p1 p2 x3 : ℝ) -
          rounded 1 c p1 p2 x3 < rho1 * p1 ∧
      c * (lowerCount 1 c rho1 rho2 p1 p2 x3 : ℝ) -
          rounded 1 c p1 p2 x3 < rho1 * p2 := by
  have hblue := lowerCount_deficit_lt_rho1_blueExcess
    hc hrho1 hrho2 hrho21 hp1 hp1' hp2 hx3 hdeficit
  constructor
  · have hle : rho1 * (p1 + p2 - 1) ≤ rho1 * p1 := by
      nlinarith [mul_nonneg hrho1 (sub_nonneg.mpr hp2')]
    exact hblue.trans_le hle
  · have hle : rho1 * (p1 + p2 - 1) ≤ rho1 * p2 := by
      nlinarith [mul_nonneg hrho1 (sub_nonneg.mpr hp1')]
    exact hblue.trans_le hle

/-- A lower-deficient arc has normalized blue mass strictly greater than
one.  This is a scalar support statement, not a path-selection result. -/
theorem lowerCount_deficit_blue_sum_gt_one
    (hc : 0 < c)
    (hrho1 : 0 ≤ rho1) (hrho2 : 0 ≤ rho2)
    (hrho21 : rho2 ≤ rho1)
    (hp1 : 0 ≤ p1) (hp1' : p1 ≤ 1)
    (hp2 : 0 ≤ p2)
    (hx3 : 0 ≤ x3)
    (hdeficit :
      rounded 1 c p1 p2 x3 <
        c * (lowerCount 1 c rho1 rho2 p1 p2 x3 : ℝ)) :
    1 < p1 + p2 := by
  have hblue := lowerCount_deficit_lt_rho1_blueExcess
    hc hrho1 hrho2 hrho21 hp1 hp1' hp2 hx3 hdeficit
  nlinarith

/-- With the normalized upper bounds, lower deficiency forces strictly
positive support in each blue component. -/
theorem lowerCount_deficit_blue_components_pos
    (hc : 0 < c)
    (hrho1 : 0 ≤ rho1) (hrho2 : 0 ≤ rho2)
    (hrho21 : rho2 ≤ rho1)
    (hp1 : 0 ≤ p1) (hp1' : p1 ≤ 1)
    (hp2 : 0 ≤ p2) (hp2' : p2 ≤ 1)
    (hx3 : 0 ≤ x3)
    (hdeficit :
      rounded 1 c p1 p2 x3 <
        c * (lowerCount 1 c rho1 rho2 p1 p2 x3 : ℝ)) :
    0 < p1 ∧ 0 < p2 := by
  have hsum := lowerCount_deficit_blue_sum_gt_one
    hc hrho1 hrho2 hrho21 hp1 hp1' hp2 hx3 hdeficit
  constructor <;> nlinarith

variable {V A : Type*} [Fintype V] [Fintype A]
variable [DecidableEq V] [DecidableEq A]
variable {tail head : A → V}
variable {I : K3Instance tail head}

omit [Fintype V] [DecidableEq V] in
/-- If the two-arc load of one path-decomposed flow exceeds its total
value, a directed path in that terminal's path space uses both arcs.
The return type does not assert positivity of its decomposition weight. -/
theorem exists_path_using_both_of_value_lt_two_loads
    {s t : V} {value : ℝ} {flow : A → ℝ}
    (hdec : PathDecomposition tail head s t value flow)
    {a b : A} (hlarge : value < flow a + flow b) :
    ∃ P : DirectedPath tail head s t,
      P.flow a = 1 ∧ P.flow b = 1 := by
  obtain ⟨weight, hweight, hsum, hreconstruct⟩ := hdec
  by_contra hnone
  push Not at hnone
  have hpoint : ∀ P : DirectedPath tail head s t,
      weight P * ((P.flow a : ℝ) + (P.flow b : ℝ)) ≤ weight P := by
    intro P
    rcases P.flow_eq_zero_or_one a with ha | ha <;>
      rcases P.flow_eq_zero_or_one b with hb | hb
    · simpa [ha, hb] using hweight P
    · simp [ha, hb]
    · simp [ha, hb]
    · exact (hnone P ha hb).elim
  have hle : flow a + flow b ≤ value := by
    rw [hreconstruct a, hreconstruct b, ← hsum,
      ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro P _
    simpa [mul_add] using hpoint P
  linarith

/-- Graph-level specialization of the scalar blue-excess inequality. -/
theorem K3FractionalFlow.lower_deficit_lt_blueExcess
    (X : K3FractionalFlow tail head I)
    (hdec : ∀ i,
      PathDecomposition tail head I.source (I.terminal i)
        (I.demand i) (X.commodity i))
    (hq : I.q = 1)
    (hrho21 : I.rho2 ≤ I.rho1)
    (a : A)
    (hdeficit :
      X.roundedAggregate a <
        I.c * (X.undiscountedLower a : ℝ)) :
    I.c * (X.undiscountedLower a : ℝ) -
        X.roundedAggregate a <
      I.rho1 *
        (X.normalized 0 a + X.normalized 1 a - 1) := by
  have hroundedEq :
      X.roundedAggregate a =
        rounded 1 I.c (X.normalized 0 a) (X.normalized 1 a)
          (X.commodity 2 a) := by
    rw [X.roundedAggregate_eq_rounded, hq]
    norm_num
  have hlowerEq :
      X.undiscountedLower a =
        lowerCount 1 I.c I.rho1 I.rho2
          (X.normalized 0 a) (X.normalized 1 a)
          (X.commodity 2 a) := by
    rw [K3FractionalFlow.undiscountedLower, lowerCount,
      X.roundedAggregate_eq_rounded, X.lowerWindow_eq_lower, hq]
    norm_num
  rw [hroundedEq, hlowerEq] at hdeficit ⊢
  exact lowerCount_deficit_lt_rho1_blueExcess
    I.e2_pos I.rho1_nonneg I.rho2_nonneg hrho21
    (X.normalized_nonneg 0 a) (X.normalized_le_one hdec 0 a)
    (X.normalized_nonneg 1 a) (X.nonneg 2 a) hdeficit

/-- Graph-level specialization of the stronger asymmetric raw-window
deficit inequality. -/
theorem K3FractionalFlow.lower_deficit_lt_rawLower
    (X : K3FractionalFlow tail head I)
    (hdec : ∀ i,
      PathDecomposition tail head I.source (I.terminal i)
        (I.demand i) (X.commodity i))
    (hq : I.q = 1)
    (a : A)
    (hdeficit :
      X.roundedAggregate a <
        I.c * (X.undiscountedLower a : ℝ)) :
    I.c * (X.undiscountedLower a : ℝ) -
        X.roundedAggregate a <
      I.rho2 * X.normalized 1 a -
        I.rho1 * (1 - X.normalized 0 a) := by
  have hroundedEq :
      X.roundedAggregate a =
        rounded 1 I.c (X.normalized 0 a) (X.normalized 1 a)
          (X.commodity 2 a) := by
    rw [X.roundedAggregate_eq_rounded, hq]
    norm_num
  have hlowerEq :
      X.undiscountedLower a =
        lowerCount 1 I.c I.rho1 I.rho2
          (X.normalized 0 a) (X.normalized 1 a)
          (X.commodity 2 a) := by
    rw [K3FractionalFlow.undiscountedLower, lowerCount,
      X.roundedAggregate_eq_rounded, X.lowerWindow_eq_lower, hq]
    norm_num
  rw [hroundedEq, hlowerEq] at hdeficit ⊢
  exact lowerCount_deficit_lt_rawLower
    I.e2_pos I.rho1_nonneg I.rho2_nonneg
    (X.normalized_nonneg 0 a) (X.normalized_le_one hdec 0 a)
    (X.normalized_nonneg 1 a) (X.nonneg 2 a) hdeficit

/-- Graph-level blue-overlap and positive-support consequence. -/
theorem K3FractionalFlow.lower_deficit_blue_support
    (X : K3FractionalFlow tail head I)
    (hdec : ∀ i,
      PathDecomposition tail head I.source (I.terminal i)
        (I.demand i) (X.commodity i))
    (hq : I.q = 1)
    (hrho21 : I.rho2 ≤ I.rho1)
    (a : A)
    (hdeficit :
      X.roundedAggregate a <
        I.c * (X.undiscountedLower a : ℝ)) :
    1 < X.normalized 0 a + X.normalized 1 a ∧
      0 < X.normalized 0 a ∧ 0 < X.normalized 1 a := by
  have hblue := lower_deficit_lt_blueExcess
    X hdec hq hrho21 a hdeficit
  have hp0nonneg := X.normalized_nonneg 0 a
  have hp1nonneg := X.normalized_nonneg 1 a
  have hp0upper := X.normalized_le_one hdec 0 a
  have hp1upper := X.normalized_le_one hdec 1 a
  have hpositive :
      0 < I.c * (X.undiscountedLower a : ℝ) -
        X.roundedAggregate a := by
    linarith
  have hsum : 1 < X.normalized 0 a + X.normalized 1 a := by
    nlinarith [I.rho1_nonneg]
  exact ⟨hsum, by nlinarith, by nlinarith⟩

/-- In the `m = q = 1` regime, a lower-deficient arc has hard lower
count exactly two or three.  This is only a pointwise classification. -/
theorem K3FractionalFlow.lower_deficit_count_eq_two_or_three
    (X : K3FractionalFlow tail head I)
    (hdec : ∀ i,
      PathDecomposition tail head I.source (I.terminal i)
        (I.demand i) (X.commodity i))
    (hm : I.m = 1) (hq : I.q = 1)
    (a : A)
    (hdeficit :
      X.roundedAggregate a <
        I.c * (X.undiscountedLower a : ℝ)) :
    X.undiscountedLower a = 2 ∨
      X.undiscountedLower a = 3 := by
  have hrho21 : I.rho2 ≤ I.rho1 :=
    I.rho2_le_rho1_of_m_q_eq_one hm hq
  have hblue :
      1 < X.normalized 0 a + X.normalized 1 a :=
    (lower_deficit_blue_support X hdec hq hrho21 a hdeficit).1
  have hrounded :
      X.roundedAggregate a =
        I.c * X.normalized 0 a +
          I.c * X.normalized 1 a + X.commodity 2 a := by
    rw [X.roundedAggregate_eq_rounded]
    unfold FoundationWindow.rounded
    rw [hq]
    norm_num
  have hrounded_gt_c : I.c < X.roundedAggregate a := by
    have hc : 0 < I.c := I.e2_pos
    have hblueMul :
        I.c < I.c * (X.normalized 0 a + X.normalized 1 a) := by
      simpa using mul_lt_mul_of_pos_left hblue hc
    rw [hrounded]
    nlinarith [X.nonneg 2 a]
  have hcastLower :
      (1 : ℝ) < (X.undiscountedLower a : ℝ) := by
    have hmul :
        I.c * (1 : ℝ) <
          I.c * (X.undiscountedLower a : ℝ) := by
      simpa using hrounded_gt_c.trans hdeficit
    by_contra hnot
    have hle : (X.undiscountedLower a : ℝ) ≤ 1 :=
      le_of_not_gt hnot
    have hmulLe :
        I.c * (X.undiscountedLower a : ℝ) ≤ I.c * 1 :=
      mul_le_mul_of_nonneg_left hle (show 0 ≤ I.c from I.e2_pos.le)
    linarith
  have hlower : 1 < X.undiscountedLower a := by
    exact_mod_cast hcastLower
  have hpositive : 0 < X.undiscountedLower a := by omega
  have htarget := X.q1Target_le_three hdec hm hq a hpositive
  have htargetCast := X.q1Target_cast a hpositive
  have hupper : X.undiscountedLower a ≤ 3 := by omega
  omega

/-- A lower-deficient arc in the `m = q = 1` regime is neither thin nor
mid.  In particular, the scalar classification does not choose a path or
carrier. -/
theorem K3FractionalFlow.lower_deficit_not_thin_or_mid
    (X : K3FractionalFlow tail head I)
    (hdec : ∀ i,
      PathDecomposition tail head I.source (I.terminal i)
        (I.demand i) (X.commodity i))
    (hm : I.m = 1) (hq : I.q = 1)
    (a : A)
    (hdeficit :
      X.roundedAggregate a <
        I.c * (X.undiscountedLower a : ℝ)) :
    ¬X.Thin a ∧ ¬X.Mid a := by
  have hcount :=
    lower_deficit_count_eq_two_or_three X hdec hm hq a hdeficit
  have hlower : 2 ≤ X.undiscountedLower a := by omega
  constructor
  · intro hthin
    have hzero :=
      (k3_window_certificate X hdec).thin_lower_zero a hthin
    omega
  · intro hmid
    have hone := X.undiscountedLower_le_one_of_mid hdec a hmid
    omega

/-- Equivalently, every lower-deficient arc in the `m = q = 1` regime
has aggregate load at least the second demand. -/
theorem K3FractionalFlow.lower_deficit_aggregate_ge_d2
    (X : K3FractionalFlow tail head I)
    (hdec : ∀ i,
      PathDecomposition tail head I.source (I.terminal i)
        (I.demand i) (X.commodity i))
    (hm : I.m = 1) (hq : I.q = 1)
    (a : A)
    (hdeficit :
      X.roundedAggregate a <
        I.c * (X.undiscountedLower a : ℝ)) :
    I.d2 ≤ X.aggregate a := by
  have hnot :=
    lower_deficit_not_thin_or_mid X hdec hm hq a hdeficit
  have hd3 : I.d3 ≤ X.aggregate a := by
    exact le_of_not_gt (by
      simpa [K3FractionalFlow.Thin] using hnot.1)
  by_contra hnotge
  have hlt : X.aggregate a < I.d2 := lt_of_not_ge hnotge
  exact hnot.2 ⟨hd3, hlt⟩

/-- If the hard lower count of a lower-deficient arc is three, then the
third normalized commodity has positive support on that arc. -/
theorem K3FractionalFlow.lower_deficit_third_support_of_count_eq_three
    (X : K3FractionalFlow tail head I)
    (hdec : ∀ i,
      PathDecomposition tail head I.source (I.terminal i)
        (I.demand i) (X.commodity i))
    (hm : I.m = 1) (hq : I.q = 1)
    (a : A)
    (hdeficit :
      X.roundedAggregate a <
        I.c * (X.undiscountedLower a : ℝ))
    (hcount : X.undiscountedLower a = 3) :
    0 < X.normalized 2 a := by
  have hrho21 : I.rho2 ≤ I.rho1 :=
    I.rho2_le_rho1_of_m_q_eq_one hm hq
  have hblue :=
    lower_deficit_lt_blueExcess X hdec hq hrho21 a hdeficit
  have hp0upper := X.normalized_le_one hdec 0 a
  have hp1upper := X.normalized_le_one hdec 1 a
  have hsumUpper :
      X.normalized 0 a + X.normalized 1 a ≤ 2 := by
    linarith
  have hrounded :
      X.roundedAggregate a =
        I.c * X.normalized 0 a +
          I.c * X.normalized 1 a + X.commodity 2 a := by
    rw [X.roundedAggregate_eq_rounded]
    unfold FoundationWindow.rounded
    rw [hq]
    norm_num
  have hx3pos : 0 < X.commodity 2 a := by
    by_contra hnotpos
    have hx3zero : X.commodity 2 a = 0 :=
      le_antisymm (le_of_not_gt hnotpos) (X.nonneg 2 a)
    rw [hcount, hrounded, hx3zero] at hblue
    norm_num at hblue
    have hsumSlack :
        0 ≤ 2 - (X.normalized 0 a + X.normalized 1 a) := by
      linarith
    have hcSlack :
        0 ≤ I.c *
          (2 - (X.normalized 0 a + X.normalized 1 a)) :=
      mul_nonneg (show 0 ≤ I.c from I.e2_pos.le) hsumSlack
    have hleft :
        I.c ≤
          I.c * 3 -
            (I.c * X.normalized 0 a +
              I.c * X.normalized 1 a) := by
      nlinarith
    have hright :
        I.rho1 *
            (X.normalized 0 a + X.normalized 1 a - 1) ≤
          I.rho1 := by
      nlinarith [mul_nonneg I.rho1_nonneg hsumSlack]
    linarith [I.rho1_lt_c]
  rw [K3FractionalFlow.normalized]
  exact div_pos hx3pos (I.demand_pos 2)

/-- Any two distinct lower-deficient arcs are comparable by directed arc
precedence. The witnessing blue commodity and path may depend on the
pair; this theorem does not return one original positive-weight blue
route through every deficient arc or a jointly feasible labelled triple. -/
theorem K3FractionalFlow.lower_deficient_arcs_comparable
    (X : K3FractionalFlow tail head I)
    (hdec : ∀ i,
      PathDecomposition tail head I.source (I.terminal i)
        (I.demand i) (X.commodity i))
    (hq : I.q = 1)
    (hrho21 : I.rho2 ≤ I.rho1)
    {a b : A}
    (ha :
      X.roundedAggregate a <
        I.c * (X.undiscountedLower a : ℝ))
    (hb :
      X.roundedAggregate b <
        I.c * (X.undiscountedLower b : ℝ))
    (hne : a ≠ b) :
    ArcPrecedes tail head a b ∨ ArcPrecedes tail head b a := by
  have haBlue := lower_deficit_blue_support
    X hdec hq hrho21 a ha
  have hbBlue := lower_deficit_blue_support
    X hdec hq hrho21 b hb
  have hoverlap :
      1 < X.normalized 0 a + X.normalized 0 b ∨
        1 < X.normalized 1 a + X.normalized 1 b := by
    by_cases hfirst :
        1 < X.normalized 0 a + X.normalized 0 b
    · exact Or.inl hfirst
    · right
      have hfirstLe :
          X.normalized 0 a + X.normalized 0 b ≤ 1 :=
        le_of_not_gt hfirst
      linarith [haBlue.1, hbBlue.1]
  rcases hoverlap with hfirst | hsecond
  · have hload :
        I.demand 0 < X.commodity 0 a + X.commodity 0 b := by
      rw [K3FractionalFlow.normalized,
        K3FractionalFlow.normalized, ← add_div] at hfirst
      simpa using (lt_div_iff₀ (I.demand_pos 0)).mp hfirst
    obtain ⟨P, hPa, hPb⟩ :=
      exists_path_using_both_of_value_lt_two_loads
        (hdec 0) hload
    exact P.arcPrecedes_comparable
      ((P.flow_eq_one_iff_mem a).mp hPa)
      ((P.flow_eq_one_iff_mem b).mp hPb) hne
  · have hload :
        I.demand 1 < X.commodity 1 a + X.commodity 1 b := by
      rw [K3FractionalFlow.normalized,
        K3FractionalFlow.normalized, ← add_div] at hsecond
      simpa using (lt_div_iff₀ (I.demand_pos 1)).mp hsecond
    obtain ⟨P, hPa, hPb⟩ :=
      exists_path_using_both_of_value_lt_two_loads
        (hdec 1) hload
    exact P.arcPrecedes_comparable
      ((P.flow_eq_one_iff_mem a).mp hPa)
      ((P.flow_eq_one_iff_mem b).mp hPb) hne

end Msverify.K3.Q2.FractionalProjection

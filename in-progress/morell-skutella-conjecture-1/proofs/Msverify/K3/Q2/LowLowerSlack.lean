/-
# Literal lower counts zero and one

The scalar equivalence and graph-level row consequences do not select
integer paths. Strict abstract E1 integer existence remains open.
-/
import Msverify.K3.Q2.FractionalProjection

namespace Msverify.K3.Q2.LowLowerSlack

open Msverify.FoundationWindow

variable {c rho1 rho2 p1 p2 p3 : ℝ}

/-- A literal zero lower is exactly normalized total at most one. -/
theorem lowerCount_eq_zero_iff_total_le_one
    (hc : 0 < c) (hrho1 : 0 ≤ rho1) (hrho21 : rho2 ≤ rho1)
    (hp2 : 0 ≤ p2) (hp3 : 0 ≤ p3) :
    lowerCount 1 c rho1 rho2 p1 p2 (c * p3) = 0 ↔ p1 + p2 + p3 ≤ 1 := by
  have hr : rounded 1 c p1 p2 (c * p3) = c * (p1 + p2 + p3) := by
    unfold rounded
    ring
  constructor
  · intro hz
    have hh := Int.le_ceil
      (max 0 (rounded 1 c p1 p2 (c * p3) + lower rho1 rho2 p1 p2 - c) / c)
    change _ ≤ (lowerCount 1 c rho1 rho2 p1 p2 (c * p3) : ℝ) at hh
    rw [hz] at hh
    norm_num at hh
    have hm := (div_le_iff₀ hc).mp hh
    have hlo : 0 ≤ lower rho1 rho2 p1 p2 := lower_nonneg
    have hmax := le_max_right 0
      (rounded 1 c p1 p2 (c * p3) + lower rho1 rho2 p1 p2 - c)
    rw [hr] at hm hmax
    nlinarith
  · intro hh
    have hblue : p1 + p2 ≤ 1 := by linarith
    have hmul := mul_le_mul_of_nonneg_right hrho21 hp2
    have hraw : rho2 * p2 - rho1 * (1 - p1) ≤ 0 := by
      nlinarith [mul_nonneg hrho1 (sub_nonneg.mpr hblue)]
    have hel : lower rho1 rho2 p1 p2 = 0 := max_eq_right hraw
    have hnonpos : rounded 1 c p1 p2 (c * p3) + lower rho1 rho2 p1 p2 - c ≤ 0 := by
      rw [hr, hel]
      nlinarith
    simp [lowerCount, max_eq_left hnonpos]

/-- Lower one has strict lower slack, but total two is possible. -/
theorem lowerCount_eq_one_total_bounds
    (hc : 0 < c) (hrho1 : 0 ≤ rho1) (hrho21 : rho2 ≤ rho1)
    (hp2 : 0 ≤ p2) (hp3 : 0 ≤ p3)
    (hone : lowerCount 1 c rho1 rho2 p1 p2 (c * p3) = 1) :
    1 < p1 + p2 + p3 ∧ p1 + p2 + p3 ≤ 2 := by
  constructor
  · by_contra hnot
    have hz := (lowerCount_eq_zero_iff_total_le_one hc hrho1 hrho21 hp2 hp3).2
      (le_of_not_gt hnot)
    omega
  · have hh := Int.le_ceil
      (max 0 (rounded 1 c p1 p2 (c * p3) + lower rho1 rho2 p1 p2 - c) / c)
    change _ ≤ (lowerCount 1 c rho1 rho2 p1 p2 (c * p3) : ℝ) at hh
    rw [hone] at hh
    norm_num at hh
    have hm := (div_le_iff₀ hc).mp hh
    have hlo : 0 ≤ lower rho1 rho2 p1 p2 := lower_nonneg
    have hmax := le_max_right 0
      (rounded 1 c p1 p2 (c * p3) + lower rho1 rho2 p1 p2 - c)
    unfold rounded at hm hmax
    nlinarith

variable {V A : Type*} [Fintype V] [Fintype A]
variable [DecidableEq V] [DecidableEq A]
variable {tail head : A → V} {I : K3Instance tail head}

theorem third_commodity_eq_c_normalized
    (X : K3FractionalFlow tail head I) (hm : I.m = 1) (a : A) :
    X.commodity 2 a = I.c * X.normalized 2 a := by
  rw [X.commodity_eq_demand_mul_normalized 2 a]
  change I.d3 * _ = _
  rw [← I.c_eq_d3_of_m_eq_one hm]

theorem graph_lower_eq_scalar
    (X : K3FractionalFlow tail head I) (hm : I.m = 1) (hq : I.q = 1) (a : A) :
    X.undiscountedLower a = lowerCount 1 I.c I.rho1 I.rho2
      (X.normalized 0 a) (X.normalized 1 a) (I.c * X.normalized 2 a) := by
  rw [K3FractionalFlow.undiscountedLower, lowerCount,
    X.roundedAggregate_eq_rounded, X.lowerWindow_eq_lower, hq,
    third_commodity_eq_c_normalized X hm a]
  norm_num

/-- Graph specialization; no path selection or rounding conclusion. -/
theorem graph_lower_zero_iff_normalized_total_le_one
    (X : K3FractionalFlow tail head I) (hm : I.m = 1) (hq : I.q = 1) (a : A) :
    X.undiscountedLower a = 0 ↔
      X.normalized 0 a + X.normalized 1 a + X.normalized 2 a ≤ 1 := by
  rw [graph_lower_eq_scalar X hm hq a]
  exact lowerCount_eq_zero_iff_total_le_one I.e2_pos I.rho1_nonneg
    (I.rho2_le_rho1_of_m_q_eq_one hm hq)
    (X.normalized_nonneg 1 a) (X.normalized_nonneg 2 a)

theorem graph_lower_one_normalized_total_bounds
    (X : K3FractionalFlow tail head I) (hm : I.m = 1) (hq : I.q = 1)
    (a : A) (hone : X.undiscountedLower a = 1) :
    1 < X.normalized 0 a + X.normalized 1 a + X.normalized 2 a ∧
      X.normalized 0 a + X.normalized 1 a + X.normalized 2 a ≤ 2 := by
  rw [graph_lower_eq_scalar X hm hq a] at hone
  exact lowerCount_eq_one_total_bounds I.e2_pos I.rho1_nonneg
    (I.rho2_le_rho1_of_m_q_eq_one hm hq)
    (X.normalized_nonneg 1 a) (X.normalized_nonneg 2 a) hone

/-- Every lower row holds when its literal lower is at most one. -/
theorem graph_low_lower_row
    (X : K3FractionalFlow tail head I) (hm : I.m = 1) (hq : I.q = 1)
    (a : A) (hlo : X.undiscountedLower a ≤ 1) :
    (X.undiscountedLower a : ℝ) ≤
      X.normalized 0 a + X.normalized 1 a + X.normalized 2 a := by
  have hn : 0 ≤ X.undiscountedLower a := by
    rw [graph_lower_eq_scalar X hm hq a]
    exact lowerCount_nonneg I.e2_pos
  have hcases : X.undiscountedLower a = 0 ∨ X.undiscountedLower a = 1 := by omega
  rcases hcases with hz | ho
  · rw [hz]
    norm_num
    exact add_nonneg (add_nonneg (X.normalized_nonneg 0 a)
      (X.normalized_nonneg 1 a)) (X.normalized_nonneg 2 a)
  · rw [ho]
    norm_num
    exact (graph_lower_one_normalized_total_bounds X hm hq a ho).1.le

/-- The original normalized point has strict thin-total slack. -/
theorem graph_thin_strict_total
    (X : K3FractionalFlow tail head I) (hm : I.m = 1) (hq : I.q = 1)
    (a : A) (hthin : X.Thin a) :
    X.normalized 0 a + X.normalized 1 a + X.normalized 2 a < 1 := by
  change X.aggregate a < I.d3 at hthin
  rw [← I.c_eq_d3_of_m_eq_one hm, X.aggregate_eq_total,
    third_commodity_eq_c_normalized X hm a] at hthin
  unfold total at hthin
  rw [hq] at hthin
  norm_num at hthin
  have hc : 0 < I.c := I.e2_pos
  nlinarith [mul_nonneg I.rho1_nonneg (X.normalized_nonneg 0 a),
    mul_nonneg I.rho2_nonneg (X.normalized_nonneg 1 a)]

/-- Strict blue slack below the middle-demand threshold, including mid arcs. -/
theorem graph_below_d2_strict_blue
    (X : K3FractionalFlow tail head I) (hq : I.q = 1)
    (a : A) (hsmall : X.aggregate a < I.d2) :
    X.normalized 0 a + X.normalized 1 a < 1 := by
  have hp := X.normalized_nonneg 0 a
  have hx := X.nonneg 2 a
  have hd := I.d2_le_d1
  rw [X.aggregate_eq_total] at hsmall
  unfold total at hsmall
  rw [hq] at hsmall
  norm_num at hsmall
  rw [I.d1_eq_c_add_rho1_of_q_eq_one hq, I.d2_eq_c_add_rho2] at hd
  have hh := mul_nonneg (sub_nonneg.mpr hd) hp
  rw [I.d2_eq_c_add_rho2] at hsmall
  have hpos : 0 < I.c + I.rho2 := by rw [← I.d2_eq_c_add_rho2]; exact I.d2_pos
  nlinarith

end Msverify.K3.Q2.LowLowerSlack

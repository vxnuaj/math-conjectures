/-
# Literal lower-count-three anchors

In the `m = q = 1` regime, an arc with literal hard lower count three
has aggregate load greater than the total demand minus `rho2`. Every
positive-lower arc has load greater than `c > rho2`. Thus an anchor and
any distinct positive-lower arc have combined load greater than total
demand and occur together on a directed path in one terminal's path
space. A strengthened return type requires positive original aggregate
load on every arc of that path, by choosing a positive-weight route in
one commodity decomposition. Ordinary graph comparability is retained.

The support assertion concerns the original real flow, not an integer
carrier, and does not prescribe one route for all positive-lower arcs.
No carrier-selection, splitting, or Q2-09 theorem is asserted here.
The companion exact endpoint gate contains an anchor-hypothesis ablation
control with two incomparable literal lower-count-one source branches.
-/
import Msverify.K3.Q2.FractionalProjection

namespace Msverify.K3.Q2.LowerThreeAnchor

open Msverify
open K3Instance K3FractionalFlow
open Msverify.K3.Q2.FractionalProjection

variable {V A : Type*} [Fintype V] [Fintype A]
variable [DecidableEq V] [DecidableEq A]
variable {tail head : A → V}
variable {I : K3Instance tail head}

/-- The literal lower-count-three branch has almost all aggregate demand.
This conclusion concerns the original real flow, not an integer carrier. -/
theorem lower_three_aggregate_gt_total_sub_rho2
    (X : K3FractionalFlow tail head I)
    (hdec : ∀ i,
      PathDecomposition tail head I.source (I.terminal i)
        (I.demand i) (X.commodity i))
    (hm : I.m = 1) (hq : I.q = 1)
    (a : A) (hthree : X.undiscountedLower a = 3) :
    I.d1 + I.d2 + I.d3 - I.rho2 < X.aggregate a := by
  have hpositive : 0 < X.undiscountedLower a := by omega
  have hsupport :=
    (k3_window_certificate X hdec).lower_support a (ne_of_gt hpositive) |>.1
  have hc : 0 < I.c := I.e2_pos
  have hthree_c_lt :
      3 * I.c < X.roundedAggregate a + X.lowerWindow a := by
    rw [hthree] at hsupport
    norm_num at hsupport
    exact (lt_div_iff₀ hc).mp hsupport
  have hp1 := X.normalized_le_one hdec 0 a
  have hp2 := X.normalized_le_one hdec 1 a
  have hx3c := PathDecomposition.flow_le_value
    (tail := tail) (head := head) (hdec 2) a
  change X.commodity 2 a ≤ I.d3 at hx3c
  rw [← I.c_eq_d3_of_m_eq_one hm] at hx3c
  have hrounded :
      X.roundedAggregate a = I.c * X.normalized 0 a +
        I.c * X.normalized 1 a + X.commodity 2 a := by
    rw [X.roundedAggregate_eq_rounded]
    unfold FoundationWindow.rounded
    rw [hq]
    norm_num
  have hrounded_le : X.roundedAggregate a ≤ 3 * I.c := by
    rw [hrounded]
    have hslack1 : 0 ≤ I.c * (1 - X.normalized 0 a) :=
      mul_nonneg hc.le (sub_nonneg.mpr hp1)
    have hslack2 : 0 ≤ I.c * (1 - X.normalized 1 a) :=
      mul_nonneg hc.le (sub_nonneg.mpr hp2)
    nlinarith
  have hmax := X.rounded_add_lower_eq_max_of_q_one hq a
  have htotal_branch : 3 * I.c < X.aggregate a - I.rho1 := by
    rw [hmax] at hthree_c_lt
    rcases max_cases (X.roundedAggregate a) (X.aggregate a - I.rho1) with
      ⟨hcase, _⟩ | ⟨hcase, _⟩
    · rw [hcase] at hthree_c_lt
      linarith
    · simpa [hcase] using hthree_c_lt
  rw [I.d1_eq_c_add_rho1_of_q_eq_one hq, I.d2_eq_c_add_rho2,
    ← I.c_eq_d3_of_m_eq_one hm]
  linarith

/-- Every positive literal lower count has aggregate load greater than
`c`. No open-regime or `m=q=1` hypothesis is needed for this support fact. -/
theorem positive_lower_aggregate_gt_c
    (X : K3FractionalFlow tail head I)
    (hdec : ∀ i,
      PathDecomposition tail head I.source (I.terminal i)
        (I.demand i) (X.commodity i))
    (a : A) (hpositive : 0 < X.undiscountedLower a) :
    I.c < X.aggregate a := by
  have hsupport :=
    (k3_window_certificate X hdec).lower_support a
      (ne_of_gt hpositive) |>.2.2.1
  have hone_int : 1 ≤ X.undiscountedLower a := by omega
  have hone : (1 : ℝ) ≤ (X.undiscountedLower a : ℝ) := by
    exact_mod_cast hone_int
  have hratio : (1 : ℝ) < X.aggregate a / I.c := hone.trans_lt hsupport
  have hc : 0 < I.c := I.e2_pos
  simpa using (lt_div_iff₀ hc).mp hratio

/-- A literal lower-three anchor and a positive-lower arc have combined
original aggregate load greater than the total original demand. -/
theorem lower_three_positive_lower_sum_gt_total
    (X : K3FractionalFlow tail head I)
    (hdec : ∀ i,
      PathDecomposition tail head I.source (I.terminal i)
        (I.demand i) (X.commodity i))
    (hm : I.m = 1) (hq : I.q = 1)
    (a b : A) (ha : X.undiscountedLower a = 3)
    (hb : 0 < X.undiscountedLower b) :
    I.d1 + I.d2 + I.d3 < X.aggregate a + X.aggregate b := by
  have hanchor := lower_three_aggregate_gt_total_sub_rho2 X hdec hm hq a ha
  have hother := positive_lower_aggregate_gt_c X hdec b hb
  linarith [I.rho2_lt_c]

omit [Fintype V] in
/-- Aggregate two-arc overload supplies a path in some terminal's path
space that uses both arcs. The witness need not be one of the original
positive-weight decomposition routes in this theorem's return type. -/
theorem exists_commodity_path_using_both_of_aggregate_sum_gt_total
    (X : K3FractionalFlow tail head I)
    (hdec : ∀ i,
      PathDecomposition tail head I.source (I.terminal i)
        (I.demand i) (X.commodity i))
    (a b : A)
    (hload : I.d1 + I.d2 + I.d3 < X.aggregate a + X.aggregate b) :
    ∃ i, ∃ P : DirectedPath tail head I.source (I.terminal i),
      P.flow a = 1 ∧ P.flow b = 1 := by
  have hsum : (∑ i, I.demand i) <
      ∑ i, (X.commodity i a + X.commodity i b) := by
    simpa [K3FractionalFlow.aggregate, Finset.sum_add_distrib,
      Fin.sum_univ_succ, K3Instance.d1, K3Instance.d2, K3Instance.d3,
      add_assoc] using hload
  obtain ⟨i, _, hi⟩ := Finset.exists_lt_of_sum_lt hsum
  obtain ⟨P, ha, hb⟩ := exists_path_using_both_of_value_lt_two_loads (hdec i) hi
  exact ⟨i, P, ha, hb⟩

omit [Fintype V] [DecidableEq V] in
/-- Two-arc overload is witnessed by a positive-weight route in a path
decomposition. Every used arc of the resulting path therefore has
strictly positive flow. The support guarantee is part of the return
type, unlike the older unrestricted path-space helper. -/
theorem exists_supported_path_using_both_of_value_lt_two_loads
    {s t : V} {value : ℝ} {flow : A → ℝ}
    (hdec : PathDecomposition tail head s t value flow)
    {a b : A} (hlarge : value < flow a + flow b) :
    ∃ P : DirectedPath tail head s t,
      P.flow a = 1 ∧ P.flow b = 1 ∧
        ∀ e, P.flow e = 1 → 0 < flow e := by
  classical
  obtain ⟨weight, hweight, hsum, hreconstruct⟩ := hdec
  have hex : ∃ P : DirectedPath tail head s t,
      0 < weight P ∧ P.flow a = 1 ∧ P.flow b = 1 := by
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
      · have hnonpos : weight P ≤ 0 :=
          le_of_not_gt fun hp => hnone P hp ha hb
        have hzero : weight P = 0 := le_antisymm hnonpos (hweight P)
        simp [hzero]
    have hle : flow a + flow b ≤ value := by
      rw [hreconstruct a, hreconstruct b, ← hsum, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro P _
      simpa [mul_add] using hpoint P
    linarith
  obtain ⟨P, hpositive, hPa, hPb⟩ := hex
  refine ⟨P, hPa, hPb, ?_⟩
  intro e hPe
  have hsingle : weight P * (P.flow e : ℝ) ≤
      ∑ Q : DirectedPath tail head s t, weight Q * (Q.flow e : ℝ) := by
    apply Finset.single_le_sum _ (Finset.mem_univ P)
    intro Q _
    exact mul_nonneg (hweight Q) (by exact_mod_cast Q.flow_nonneg e)
  have hle : weight P ≤ flow e := by
    rw [hreconstruct e]
    simpa [hPe] using hsingle
  exact hpositive.trans_le hle

omit [Fintype V] in
/-- Aggregate two-arc overload gives a path in some terminal's path
space that uses both arcs and lies wholly in the positive support of
the original aggregate flow. -/
theorem exists_supported_commodity_path_of_aggregate_sum_gt_total
    (X : K3FractionalFlow tail head I)
    (hdec : ∀ i,
      PathDecomposition tail head I.source (I.terminal i)
        (I.demand i) (X.commodity i))
    (a b : A)
    (hload : I.d1 + I.d2 + I.d3 < X.aggregate a + X.aggregate b) :
    ∃ i, ∃ P : DirectedPath tail head I.source (I.terminal i),
      P.flow a = 1 ∧ P.flow b = 1 ∧
        ∀ e, P.flow e = 1 → 0 < X.aggregate e := by
  have hsum : (∑ i, I.demand i) <
      ∑ i, (X.commodity i a + X.commodity i b) := by
    simpa [K3FractionalFlow.aggregate, Finset.sum_add_distrib,
      Fin.sum_univ_succ, K3Instance.d1, K3Instance.d2, K3Instance.d3,
      add_assoc] using hload
  obtain ⟨i, _, hi⟩ := Finset.exists_lt_of_sum_lt hsum
  obtain ⟨P, ha, hb, hsupport⟩ :=
    exists_supported_path_using_both_of_value_lt_two_loads (hdec i) hi
  refine ⟨i, P, ha, hb, ?_⟩
  intro e he
  have hle : X.commodity i e ≤ X.aggregate e :=
    Finset.single_le_sum (fun j _ => X.nonneg j e) (Finset.mem_univ i)
  exact (hsupport e he).trans_le hle

/-- A literal lower-three anchor and any positive-lower arc lie on a
common directed path contained in the positive support of the original
aggregate flow. The path's terminal and decomposition route may depend
on this pair. This is not an assertion about a chosen carrier's support. -/
theorem lower_three_positive_lower_supported_path
    (X : K3FractionalFlow tail head I)
    (hdec : ∀ i,
      PathDecomposition tail head I.source (I.terminal i)
        (I.demand i) (X.commodity i))
    (hm : I.m = 1) (hq : I.q = 1)
    (a b : A) (ha : X.undiscountedLower a = 3)
    (hb : 0 < X.undiscountedLower b) :
    ∃ i, ∃ P : DirectedPath tail head I.source (I.terminal i),
      P.flow a = 1 ∧ P.flow b = 1 ∧
        ∀ e, P.flow e = 1 → 0 < X.aggregate e := by
  exact exists_supported_commodity_path_of_aggregate_sum_gt_total X hdec a b
    (lower_three_positive_lower_sum_gt_total X hdec hm hq a b ha hb)

/-- Literal lower-three anchors are comparable, in the full graph, with
every distinct positive-lower arc. This does not assert comparability in
the support of an arbitrarily chosen integral carrier. -/
theorem lower_three_positive_lower_arcs_comparable
    (X : K3FractionalFlow tail head I)
    (hdec : ∀ i,
      PathDecomposition tail head I.source (I.terminal i)
        (I.demand i) (X.commodity i))
    (hm : I.m = 1) (hq : I.q = 1)
    {a b : A} (ha : X.undiscountedLower a = 3)
    (hb : 0 < X.undiscountedLower b) (hne : a ≠ b) :
    ArcPrecedes tail head a b ∨ ArcPrecedes tail head b a := by
  obtain ⟨_i, P, hPa, hPb⟩ :=
    exists_commodity_path_using_both_of_aggregate_sum_gt_total X hdec a b
      (lower_three_positive_lower_sum_gt_total X hdec hm hq a b ha hb)
  exact P.arcPrecedes_comparable ((P.flow_eq_one_iff_mem a).mp hPa)
    ((P.flow_eq_one_iff_mem b).mp hPb) hne

end Msverify.K3.Q2.LowerThreeAnchor

/-
# GraphAlgebra.lean — graph-level scalar interface for Q1

This file derives the normalized Q1 parameters and the five grouped
positive-entry rows from the exact K3 graph data in the open
`m = q = 1` regime.  It is the scalar part of Q1-01/Q1-20; ordering
and run compression are handled separately.
-/
import Msverify.K3.Q1.PC1FrameSemantics
import Msverify.K3.Core.PC1Preliminary

namespace Msverify

open K3Instance K3FractionalFlow

variable {V A : Type*} [Fintype V] [Fintype A]
variable [DecidableEq V] [DecidableEq A]
variable {tail head : A → V}
variable {I : K3Instance tail head}

namespace K3Instance

theorem d1_eq_c_add_rho1_of_q_eq_one
    (I : K3Instance tail head) (hq : I.q = 1) :
    I.d1 = I.c + I.rho1 := by
  unfold rho1 e1 c
  rw [hq]
  norm_num

/-- The normalized parameters used by both Q1 ordered models. -/
noncomputable def q1Parameters
    (I : K3Instance tail head)
    (hm : I.m = 1) (hq : I.q = 1)
    (hopen : I.OpenRegime) : K3.Q1.Parameters where
  alpha := I.rho1 / I.c
  beta := I.rho2 / I.c
  beta_pos := div_pos hopen I.e2_pos
  beta_le_alpha := by
    exact (div_le_div_iff_of_pos_right I.e2_pos).2
      (I.rho2_le_rho1_of_m_q_eq_one hm hq)
  alpha_lt_one := by
    exact (div_lt_one I.e2_pos).2 I.rho1_lt_c

@[simp] theorem q1Parameters_alpha
    (I : K3Instance tail head)
    (hm : I.m = 1) (hq : I.q = 1)
    (hopen : I.OpenRegime) :
    (I.q1Parameters hm hq hopen).alpha = I.rho1 / I.c := rfl

@[simp] theorem q1Parameters_beta
    (I : K3Instance tail head)
    (hm : I.m = 1) (hq : I.q = 1)
    (hopen : I.OpenRegime) :
    (I.q1Parameters hm hq hopen).beta = I.rho2 / I.c := rfl

end K3Instance

namespace K3FractionalFlow

noncomputable def q1Mass12
    (X : K3FractionalFlow tail head I) (a : A) : ℝ :=
  (X.commodity 0 a + X.commodity 1 a) / I.c

noncomputable def q1Mass3
    (X : K3FractionalFlow tail head I) (a : A) : ℝ :=
  X.commodity 2 a / I.c

noncomputable def q1TotalMass
    (X : K3FractionalFlow tail head I) (a : A) : ℝ :=
  X.aggregate a / I.c

theorem q1Mass_total
    (X : K3FractionalFlow tail head I) (a : A) :
    X.q1Mass12 a + X.q1Mass3 a = X.q1TotalMass a := by
  unfold q1Mass12 q1Mass3 q1TotalMass aggregate
  simp [Fin.sum_univ_succ]
  ring

theorem q1Mass12_nonneg
    (X : K3FractionalFlow tail head I) (a : A) :
    0 ≤ X.q1Mass12 a := by
  exact div_nonneg
    (add_nonneg (X.nonneg 0 a) (X.nonneg 1 a))
    I.e2_pos.le

theorem q1Mass3_nonneg
    (X : K3FractionalFlow tail head I) (a : A) :
    0 ≤ X.q1Mass3 a :=
  div_nonneg (X.nonneg 2 a) I.e2_pos.le

theorem q1Mass_boxes
    (X : K3FractionalFlow tail head I)
    (hdec : ∀ i,
      PathDecomposition tail head I.source (I.terminal i)
        (I.demand i) (X.commodity i))
    (hm : I.m = 1) (hq : I.q = 1)
    (hopen : I.OpenRegime) (a : A) :
    X.q1Mass12 a ≤
        2 + (I.q1Parameters hm hq hopen).alpha +
          (I.q1Parameters hm hq hopen).beta ∧
      X.q1Mass3 a ≤ 1 := by
  have h1 :=
    PathDecomposition.flow_le_value
      (tail := tail) (head := head) (hdec 0) a
  have h2 :=
    PathDecomposition.flow_le_value
      (tail := tail) (head := head) (hdec 1) a
  have h3 :=
    PathDecomposition.flow_le_value
      (tail := tail) (head := head) (hdec 2) a
  have hd1 := I.d1_eq_c_add_rho1_of_q_eq_one hq
  have hd2 := I.d2_eq_c_add_rho2
  have hd3 := I.c_eq_d3_of_m_eq_one hm
  have hc : 0 < I.c := I.e2_pos
  change X.commodity 0 a ≤ I.d1 at h1
  change X.commodity 1 a ≤ I.d2 at h2
  constructor
  · unfold q1Mass12
    simp only [K3Instance.q1Parameters_alpha,
      K3Instance.q1Parameters_beta]
    rw [div_le_iff₀ hc]
    rw [hd1] at h1
    rw [hd2] at h2
    have hscale :
        (2 + I.rho1 / I.c + I.rho2 / I.c) * I.c =
          2 * I.c + I.rho1 + I.rho2 := by
      field_simp [ne_of_gt hc]
    rw [hscale]
    nlinarith
  · unfold q1Mass3
    apply (div_le_one hc).2
    rw [hd3]
    simpa [K3Instance.d3] using h3

/-- Natural target attached to a positive lower-count entry. -/
noncomputable def q1Target
    (X : K3FractionalFlow tail head I) (a : A) : ℕ :=
  (X.undiscountedLower a).toNat

theorem q1Target_cast
    (X : K3FractionalFlow tail head I) (a : A)
    (hpositive : 0 < X.undiscountedLower a) :
    (X.q1Target a : ℤ) = X.undiscountedLower a := by
  unfold q1Target
  exact Int.toNat_of_nonneg (le_of_lt hpositive)

theorem q1Target_pos
    (X : K3FractionalFlow tail head I) (a : A)
    (hpositive : 0 < X.undiscountedLower a) :
    0 < X.q1Target a := by
  have hcast := X.q1Target_cast a hpositive
  omega

theorem q1Target_le_three
    (X : K3FractionalFlow tail head I)
    (hdec : ∀ i,
      PathDecomposition tail head I.source (I.terminal i)
        (I.demand i) (X.commodity i))
    (hm : I.m = 1) (hq : I.q = 1)
    (a : A) (hpositive : 0 < X.undiscountedLower a) :
    X.q1Target a ≤ 3 := by
  have hsupport :=
    (k3_window_certificate X hdec).lower_support a
      (ne_of_gt hpositive) |>.1
  have hlower :=
    (k3_window_certificate X hdec).lower_bounds a |>.2.2
  have hp1 := X.normalized_le_one hdec 0 a
  have hp2 := X.normalized_le_one hdec 1 a
  have hx3 :=
    (k3_window_certificate X hdec).commodity3_bound a |>.2
  have he3c : I.e3 = I.c := by
    unfold K3Instance.e3
    rw [← I.c_eq_d3_of_m_eq_one hm]
  have hx3c : X.commodity 2 a ≤ I.c := by
    rw [← he3c]
    exact hx3
  have hrho := I.rho2_lt_e3.trans_le I.e3_le_e2
  change I.rho2 < I.c at hrho
  have hc : 0 < I.c := I.e2_pos
  have hrounded :
      X.roundedAggregate a =
        I.c * X.normalized 0 a +
          I.c * X.normalized 1 a +
          X.commodity 2 a := by
    rw [X.roundedAggregate_eq_rounded]
    unfold FoundationWindow.rounded
    rw [hq]
    norm_num
  have hltFour :
      (X.undiscountedLower a : ℝ) < 4 := by
    have hnum :
        X.roundedAggregate a + X.lowerWindow a <
          4 * I.c := by
      rw [hrounded]
      have hp1slack :
          0 ≤ I.c * (1 - X.normalized 0 a) :=
        mul_nonneg hc.le (sub_nonneg.mpr hp1)
      have hp2slack :
          0 ≤ I.c * (1 - X.normalized 1 a) :=
        mul_nonneg hc.le (sub_nonneg.mpr hp2)
      nlinarith
    have hratio :
        (X.roundedAggregate a + X.lowerWindow a) / I.c < 4 := by
      exact (div_lt_iff₀ hc).2 (by nlinarith)
    exact hsupport.trans hratio
  have hInt : X.undiscountedLower a < 4 := by
    exact_mod_cast hltFour
  rw [← X.q1Target_cast a hpositive] at hInt
  omega

theorem q1_branchA_identity
    (X : K3FractionalFlow tail head I)
    (hq : I.q = 1) (a : A) :
    X.roundedAggregate a +
        (I.rho2 * X.normalized 1 a -
          I.rho1 * (1 - X.normalized 0 a)) =
      X.aggregate a - I.rho1 := by
  rw [X.aggregate_eq_total, X.roundedAggregate_eq_rounded]
  unfold FoundationWindow.total FoundationWindow.rounded
  rw [hq]
  norm_num
  ring

theorem q1_branchB_target_le_two
    (X : K3FractionalFlow tail head I)
    (hdec : ∀ i,
      PathDecomposition tail head I.source (I.terminal i)
        (I.demand i) (X.commodity i))
    (hm : I.m = 1) (hq : I.q = 1)
    (a : A) (hpositive : 0 < X.undiscountedLower a)
    (hbranch :
      I.rho2 * X.normalized 1 a -
          I.rho1 * (1 - X.normalized 0 a) ≤ 0) :
    X.q1Target a ≤ 2 := by
  have hsupport :=
    (k3_window_certificate X hdec).lower_support a
      (ne_of_gt hpositive) |>.1
  have hlower : X.lowerWindow a = 0 := by
    rw [X.lowerWindow_eq_lower]
    unfold FoundationWindow.lower
    rw [max_eq_right hbranch]
  have hrounded :
      X.roundedAggregate a =
        I.c * X.normalized 0 a +
          I.c * X.normalized 1 a +
          X.commodity 2 a := by
    rw [X.roundedAggregate_eq_rounded]
    unfold FoundationWindow.rounded
    rw [hq]
    norm_num
  have hp1 := X.normalized_le_one hdec 0 a
  have hp2 := X.normalized_le_one hdec 1 a
  have hx3 :=
    (k3_window_certificate X hdec).commodity3_bound a |>.2
  have he3c : I.e3 = I.c := by
    unfold K3Instance.e3
    rw [← I.c_eq_d3_of_m_eq_one hm]
  have hx3c : X.commodity 2 a ≤ I.c := by
    rw [← he3c]
    exact hx3
  have hc : 0 < I.c := I.e2_pos
  have htLtThree :
      (X.undiscountedLower a : ℝ) < 3 := by
    rw [hlower, hrounded] at hsupport
    norm_num at hsupport
    have hratio :
        (I.c * X.normalized 0 a +
          I.c * X.normalized 1 a +
          X.commodity 2 a) / I.c ≤ 3 := by
      apply (div_le_iff₀ hc).2
      have hp1slack :
          0 ≤ I.c * (1 - X.normalized 0 a) :=
        mul_nonneg hc.le (sub_nonneg.mpr hp1)
      have hp2slack :
          0 ≤ I.c * (1 - X.normalized 1 a) :=
        mul_nonneg hc.le (sub_nonneg.mpr hp2)
      nlinarith
    exact hsupport.trans_le hratio
  have htInt : X.undiscountedLower a < 3 := by
    exact_mod_cast htLtThree
  rw [← X.q1Target_cast a hpositive] at htInt
  omega

/-- Q1-01/Q1-02 scalar entry correspondence.  Every positive graph
entry yields one of `A1,A2,A3,B1,B2` with the exact actual grouped
masses. -/
theorem exists_q1GroupedEntry
    (X : K3FractionalFlow tail head I)
    (hdec : ∀ i,
      PathDecomposition tail head I.source (I.terminal i)
        (I.demand i) (X.commodity i))
    (hm : I.m = 1) (hq : I.q = 1)
    (hopen : I.OpenRegime)
    (a : A) (hpositive : 0 < X.undiscountedLower a) :
    ∃ e : K3.Q1.GroupedEntry (I.q1Parameters hm hq hopen),
      e.mass12 = X.q1Mass12 a ∧
      e.mass3 = X.q1Mass3 a ∧
      e.kind.target = X.q1Target a := by
  let p := I.q1Parameters hm hq hopen
  let t := X.q1Target a
  have htpos : 0 < t := X.q1Target_pos a hpositive
  have htthree : t ≤ 3 :=
    X.q1Target_le_three hdec hm hq a hpositive
  have hboxes := X.q1Mass_boxes hdec hm hq hopen a
  have hm12nonneg := X.q1Mass12_nonneg a
  have hm3nonneg := X.q1Mass3_nonneg a
  have hc : 0 < I.c := I.e2_pos
  have htcast :
      (t : ℝ) = (X.undiscountedLower a : ℝ) := by
    exact_mod_cast X.q1Target_cast a hpositive
  have hsupport :=
    (k3_window_certificate X hdec).lower_support a
      (ne_of_gt hpositive) |>.1
  by_cases hbranch :
      0 <
        I.rho2 * X.normalized 1 a -
          I.rho1 * (1 - X.normalized 0 a)
  · have hlower :
        X.lowerWindow a =
          I.rho2 * X.normalized 1 a -
            I.rho1 * (1 - X.normalized 0 a) := by
      rw [X.lowerWindow_eq_lower]
      unfold FoundationWindow.lower
      rw [max_eq_left hbranch.le]
    have hidentity := X.q1_branchA_identity hq a
    have hrow :
        (t : ℝ) + p.alpha <
          X.q1Mass12 a + X.q1Mass3 a := by
      rw [hlower, hidentity] at hsupport
      rw [X.q1Mass_total]
      dsimp [p]
      unfold q1TotalMass
      rw [htcast]
      have hscaled :=
        (lt_div_iff₀ hc).mp hsupport
      have htargetScaled :
          I.c * (X.undiscountedLower a : ℝ) + I.rho1 <
            X.aggregate a := by
        nlinarith
      apply (lt_div_iff₀ hc).2
      have hcancel :
          (I.rho1 / I.c) * I.c = I.rho1 := by
        field_simp [ne_of_gt hc]
      nlinarith
    have htCases : t = 1 ∨ t = 2 ∨ t = 3 := by omega
    rcases htCases with ht | ht | ht
    · refine ⟨{
          kind := .a1
          mass12 := X.q1Mass12 a
          mass3 := X.q1Mass3 a
          mass12_nonneg := hm12nonneg
          mass3_nonneg := hm3nonneg
          mass12_box := hboxes.1
          mass3_box := hboxes.2
          entry_row := ?_ },
        rfl, rfl, by
          simpa [K3.Q1.EntryKind.target] using ht.symm⟩
      simpa [K3.Q1.EntryKind.isAnchor,
        K3.Q1.EntryKind.target, ht, p] using hrow
    · refine ⟨{
          kind := .a2
          mass12 := X.q1Mass12 a
          mass3 := X.q1Mass3 a
          mass12_nonneg := hm12nonneg
          mass3_nonneg := hm3nonneg
          mass12_box := hboxes.1
          mass3_box := hboxes.2
          entry_row := ?_ },
        rfl, rfl, by
          simpa [K3.Q1.EntryKind.target] using ht.symm⟩
      simpa [K3.Q1.EntryKind.isAnchor,
        K3.Q1.EntryKind.target, ht, p] using hrow
    · refine ⟨{
          kind := .a3
          mass12 := X.q1Mass12 a
          mass3 := X.q1Mass3 a
          mass12_nonneg := hm12nonneg
          mass3_nonneg := hm3nonneg
          mass12_box := hboxes.1
          mass3_box := hboxes.2
          entry_row := ?_ },
        rfl, rfl, by
          simpa [K3.Q1.EntryKind.target] using ht.symm⟩
      simpa [K3.Q1.EntryKind.isAnchor,
        K3.Q1.EntryKind.target, ht, p] using hrow
  · have hbranch' :
        I.rho2 * X.normalized 1 a -
            I.rho1 * (1 - X.normalized 0 a) ≤ 0 :=
      le_of_not_gt hbranch
    have htTwo :=
      X.q1_branchB_target_le_two hdec hm hq a hpositive hbranch'
    have hlower : X.lowerWindow a = 0 := by
      rw [X.lowerWindow_eq_lower]
      unfold FoundationWindow.lower
      rw [max_eq_right hbranch']
    have hrounded :
        X.roundedAggregate a =
          I.c * X.normalized 0 a +
            I.c * X.normalized 1 a +
            X.commodity 2 a := by
      rw [X.roundedAggregate_eq_rounded]
      unfold FoundationWindow.rounded
      rw [hq]
      norm_num
    have hbase :
        (t : ℝ) <
          X.normalized 0 a + X.normalized 1 a +
            X.q1Mass3 a := by
      rw [hlower, hrounded] at hsupport
      norm_num at hsupport
      rw [htcast]
      calc
        (X.undiscountedLower a : ℝ) <
            (I.c * X.normalized 0 a +
              I.c * X.normalized 1 a +
              X.commodity 2 a) / I.c := hsupport
        _ = X.normalized 0 a + X.normalized 1 a +
              X.q1Mass3 a := by
          unfold q1Mass3
          field_simp [ne_of_gt hc]
    have hd1 := I.d1_eq_c_add_rho1_of_q_eq_one hq
    have hd2 := I.d2_eq_c_add_rho2
    have hp1 := X.normalized_nonneg 0 a
    have hmass12 :
        X.q1Mass12 a / (1 + p.beta) =
          (I.d1 * X.normalized 0 a +
            I.d2 * X.normalized 1 a) / I.d2 := by
      unfold q1Mass12
      rw [X.commodity_eq_demand_mul_normalized 0 a,
        X.commodity_eq_demand_mul_normalized 1 a]
      have hdenom :
          1 + I.rho2 / I.c = I.d2 / I.c := by
        rw [hd2]
        field_simp [ne_of_gt hc]
      change
        (I.d1 * X.normalized 0 a +
              I.d2 * X.normalized 1 a) / I.c /
            (1 + I.rho2 / I.c) =
          _
      rw [hdenom]
      field_simp [ne_of_gt hc, ne_of_gt I.d2_pos]
    have hratio :
        X.normalized 0 a + X.normalized 1 a ≤
          X.q1Mass12 a / (1 + p.beta) := by
      rw [hmass12]
      apply (le_div_iff₀ I.d2_pos).2
      have hdemand := I.d2_le_d1
      nlinarith
    have hrow :
        (t : ℝ) <
          X.q1Mass12 a / (1 + p.beta) +
            X.q1Mass3 a :=
      hbase.trans_le (by linarith)
    have htCases : t = 1 ∨ t = 2 := by omega
    rcases htCases with ht | ht
    · refine ⟨{
          kind := .b1
          mass12 := X.q1Mass12 a
          mass3 := X.q1Mass3 a
          mass12_nonneg := hm12nonneg
          mass3_nonneg := hm3nonneg
          mass12_box := hboxes.1
          mass3_box := hboxes.2
          entry_row := ?_ },
        rfl, rfl, by
          simpa [K3.Q1.EntryKind.target] using ht.symm⟩
      simpa [K3.Q1.EntryKind.isAnchor,
        K3.Q1.EntryKind.target, ht, p] using hrow
    · refine ⟨{
          kind := .b2
          mass12 := X.q1Mass12 a
          mass3 := X.q1Mass3 a
          mass12_nonneg := hm12nonneg
          mass3_nonneg := hm3nonneg
          mass12_box := hboxes.1
          mass3_box := hboxes.2
          entry_row := ?_ },
        rfl, rfl, by
          simpa [K3.Q1.EntryKind.target] using ht.symm⟩
      simpa [K3.Q1.EntryKind.isAnchor,
        K3.Q1.EntryKind.target, ht, p] using hrow

end K3FractionalFlow

end Msverify

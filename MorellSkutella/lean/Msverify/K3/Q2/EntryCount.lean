/-
# EntryCount.lean — a proved auxiliary for Q2-09

In the open `m = q = 1` regime, the baseline deficit of a finite-cap
cut is at most the number of lower-positive entering arcs.  Equivalently,
the path-independent residual box with lower bound `(L - 1)⁺` and unit
capacity on every thin or mid arc satisfies every Hoffman cut.

This theorem does not select the common `s`--`t₃` path required by Q2-09.
-/
import Msverify.K3.Q2.Foundation
import Msverify.K3.Q1.GraphAlgebra

namespace Msverify.K3.Q2.EntryCount

open Msverify
open K3Instance K3FractionalFlow
open Msverify.K3.Q2.Foundation

variable {V A : Type*} [Fintype V] [Fintype A]
variable [DecidableEq V] [DecidableEq A]
variable {tail head : A → V}
variable {I : K3Instance tail head}

/-- The lower count left after reserving one possible `t₃` unit. -/
noncomputable def shiftedLower
    (X : K3FractionalFlow tail head I) (a : A) : ℤ :=
  max (X.undiscountedLower a - 1) 0

/-- Pointwise identity used to remove one unit from every positive lower
entry. -/
theorem lower_sub_positiveIndicator
    (X : K3FractionalFlow tail head I) (a : A) :
    X.undiscountedLower a -
        (if 1 ≤ X.undiscountedLower a then 1 else 0) =
      shiftedLower X a := by
  have hnonneg := X.undiscountedLower_nonneg a
  unfold shiftedLower
  split_ifs <;> omega

omit [Fintype V] [DecidableEq A] in
/-- The shifted lower count is nonnegative. -/
theorem shiftedLower_nonneg
    (X : K3FractionalFlow tail head I) (a : A) :
    0 ≤ shiftedLower X a := by
  unfold shiftedLower
  omega

/-- Removing one from each positive lower entry is exactly summing the
shifted lower bounds. -/
theorem sum_shiftedLower_eq_lower_sub_positiveEntries
    (X : K3FractionalFlow tail head I)
    (S : Finset V) :
    (∑ a ∈ inCut tail head S, X.undiscountedLower a) -
        (((inCut tail head S).filter fun a =>
            1 ≤ X.undiscountedLower a).card : ℤ) =
      ∑ a ∈ inCut tail head S, shiftedLower X a := by
  classical
  rw [← Finset.sum_boole
    (R := ℤ)
    (fun a => 1 ≤ X.undiscountedLower a)
    (inCut tail head S)]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a _
  exact lower_sub_positiveIndicator X a

/-- In the open `m=q=1` regime, one shifted lower unit costs at most one
largest demand of aggregate load.

The only delicate case is `L=3`.  Since `x'≤3c`, target three must use
the `x-ρ₁` branch of `x'+ℓ=max(x',x-ρ₁)`, which yields
`x>3c+ρ₁>2d₁`. -/
theorem shiftedLower_mul_d1_le_aggregate
    (X : K3FractionalFlow tail head I)
    (hdec : ∀ i,
      PathDecomposition tail head I.source (I.terminal i)
        (I.demand i) (X.commodity i))
    (hm : I.m = 1) (hq : I.q = 1)
    (a : A) :
    I.d1 * (shiftedLower X a : ℝ) ≤ X.aggregate a := by
  have haggregate_nonneg : 0 ≤ X.aggregate a := by
    unfold K3FractionalFlow.aggregate
    exact Finset.sum_nonneg fun i _ => X.nonneg i a
  by_cases hpositive : 0 < X.undiscountedLower a
  · have htarget :=
      X.q1Target_le_three hdec hm hq a hpositive
    have htarget_cast := X.q1Target_cast a hpositive
    have hlower_le_three : X.undiscountedLower a ≤ 3 := by
      omega
    have hlower_ge_one : 1 ≤ X.undiscountedLower a := by omega
    have hd1 :
        I.d1 = I.c + I.rho1 :=
      I.d1_eq_c_add_rho1_of_q_eq_one hq
    have hc : 0 < I.c := I.e2_pos
    have hd1_pos : 0 < I.d1 := I.d1_pos
    have hrho1 : I.rho1 < I.c := I.rho1_lt_c
    rcases (show
        X.undiscountedLower a = 1 ∨
          X.undiscountedLower a = 2 ∨
          X.undiscountedLower a = 3 by omega) with
        hL | hL
    · simp [shiftedLower, hL, haggregate_nonneg]
    · rcases hL with hL | hL
      · have hsupport :=
          (k3_window_certificate X hdec).lower_support a
            (ne_of_gt hpositive) |>.2.2.1
        have htwo_c_lt :
            2 * I.c < X.aggregate a := by
          rw [hL] at hsupport
          norm_num at hsupport
          exact (lt_div_iff₀ hc).mp hsupport
        have hd1_lt : I.d1 < 2 * I.c := by
          rw [hd1]
          linarith
        simp only [shiftedLower, hL]
        norm_num
        linarith
      · have hsupport :=
          (k3_window_certificate X hdec).lower_support a
            (ne_of_gt hpositive) |>.1
        have hthree_c_lt :
            3 * I.c <
              X.roundedAggregate a + X.lowerWindow a := by
          rw [hL] at hsupport
          norm_num at hsupport
          exact (lt_div_iff₀ hc).mp hsupport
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
        have hrounded :
            X.roundedAggregate a =
              I.c * X.normalized 0 a +
                I.c * X.normalized 1 a +
                X.commodity 2 a := by
          rw [X.roundedAggregate_eq_rounded]
          unfold FoundationWindow.rounded
          rw [hq]
          norm_num
        have hrounded_le :
            X.roundedAggregate a ≤ 3 * I.c := by
          rw [hrounded]
          have hp1slack :
              0 ≤ I.c * (1 - X.normalized 0 a) :=
            mul_nonneg hc.le (sub_nonneg.mpr hp1)
          have hp2slack :
              0 ≤ I.c * (1 - X.normalized 1 a) :=
            mul_nonneg hc.le (sub_nonneg.mpr hp2)
          nlinarith
        have hmax :=
          X.rounded_add_lower_eq_max_of_q_one hq a
        have htotal_branch :
            3 * I.c < X.aggregate a - I.rho1 := by
          rw [hmax] at hthree_c_lt
          rcases max_cases
              (X.roundedAggregate a)
              (X.aggregate a - I.rho1) with
              ⟨hcase, _⟩ | ⟨hcase, _⟩
          · rw [hcase] at hthree_c_lt
            linarith
          · simpa [hcase] using hthree_c_lt
        simp only [shiftedLower, hL]
        norm_num
        rw [hd1]
        linarith
  · have hzero : X.undiscountedLower a = 0 := by
      have hnonneg := X.undiscountedLower_nonneg a
      omega
    simp [shiftedLower, hzero, haggregate_nonneg]

/-- Aggregate supply of the original fractional flow on a vertex set. -/
noncomputable def aggregateBalance
    (I : K3Instance tail head) (S : Finset V) : ℝ :=
  (if I.source ∈ S then I.d1 + I.d2 + I.d3 else 0) -
    (if I.terminal 0 ∈ S then I.d1 else 0) -
    (if I.terminal 1 ∈ S then I.d2 else 0) -
    (if I.terminal 2 ∈ S then I.d3 else 0)

/-- Complete source/terminal-placement inequality behind ENTRY-COUNT.
All sixteen placements are discharged explicitly by `split_ifs`.

The open-regime hypothesis is used only for the strict coefficient of
the `t₃` indicator. -/
theorem supply_gap_lt_one
    (hm : I.m = 1) (hq : I.q = 1)
    (hopen : I.OpenRegime)
    (S : Finset V) :
    ((∑ v ∈ S, lowerSupply tail head I v : ℤ) : ℝ) -
        aggregateBalance I S / I.d1 < 1 := by
  have hd1 :
      I.d1 = I.c + I.rho1 :=
    I.d1_eq_c_add_rho1_of_q_eq_one hq
  have hd2 :
      I.d2 = I.c + I.rho2 :=
    I.d2_eq_c_add_rho2
  have hd3 : I.d3 = I.c := by
    symm
    exact I.c_eq_d3_of_m_eq_one hm
  have hc : 0 < I.c := I.e2_pos
  have hd1pos : 0 < I.d1 := I.d1_pos
  have hrho1 : I.rho1 < I.c := I.rho1_lt_c
  have hrho12 : I.rho2 ≤ I.rho1 :=
    I.rho2_le_rho1_of_m_q_eq_one hm hq
  have hrho2pos : 0 < I.rho2 := hopen
  rw [lowerSupply_sum]
  rw [hq]
  norm_num
  unfold aggregateBalance
  rw [hd1, hd2, hd3]
  have hdenom : 0 < I.c + I.rho1 := by
    rw [← hd1]
    exact hd1pos
  split_ifs <;>
    field_simp [ne_of_gt hdenom] <;>
    nlinarith

/-- **ENTRY-COUNT.** On every finite-cap cut, the baseline deficit is
at most the number of lower-positive entering arcs.

This is a genuine all-graph theorem.  It is not the simultaneous path
selection theorem Q2-09. -/
theorem baselineDeficit_le_positiveEntries
    (X : K3FractionalFlow tail head I)
    (hdec : ∀ i,
      PathDecomposition tail head I.source (I.terminal i)
        (I.demand i) (X.commodity i))
    (hm : I.m = 1) (hq : I.q = 1)
    (hopen : I.OpenRegime)
    (S : Finset V)
    (hfinite : FiniteCap X S) :
    baselineDeficit X S ≤
      (((inCut tail head S).filter fun a =>
          1 ≤ X.undiscountedLower a).card : ℕ) := by
  classical
  let k : ℤ := ((outCut tail head S).card : ℤ)
  let shiftedSum : ℤ :=
    ∑ a ∈ inCut tail head S, shiftedLower X a
  have hd1pos : 0 < I.d1 := I.d1_pos
  have hshifted :
      I.d1 * (shiftedSum : ℝ) ≤
        ∑ a ∈ inCut tail head S, X.aggregate a := by
    dsimp [shiftedSum]
    push_cast
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun a _ =>
      shiftedLower_mul_d1_le_aggregate X hdec hm hq a
  have hout :
      (∑ a ∈ outCut tail head S, X.aggregate a) ≤
        (k : ℝ) * I.d1 := by
    dsimp [k]
    push_cast
    calc
      (∑ a ∈ outCut tail head S, X.aggregate a) ≤
          ∑ _a ∈ outCut tail head S, I.d1 := by
            apply Finset.sum_le_sum
            intro a ha
            have hload_lt : X.aggregate a < I.d2 :=
              (finiteCap_iff_no_fat_exit X S).mp hfinite a ha
            exact hload_lt.le.trans I.d2_le_d1
      _ = ((outCut tail head S).card : ℝ) * I.d1 := by
        simp
  have hcross := X.aggregate_cut_identity S
  have hcross' :
      (∑ a ∈ inCut tail head S, X.aggregate a) =
        (∑ a ∈ outCut tail head S, X.aggregate a) -
          aggregateBalance I S := by
    unfold aggregateBalance
    linarith
  have hshifted_bound :
      (shiftedSum : ℝ) ≤
        (k : ℝ) - aggregateBalance I S / I.d1 := by
    have hquotient :
        (k : ℝ) - aggregateBalance I S / I.d1 =
          ((k : ℝ) * I.d1 - aggregateBalance I S) / I.d1 := by
      field_simp [ne_of_gt hd1pos]
    rw [hquotient]
    apply (le_div_iff₀ hd1pos).2
    rw [hcross'] at hshifted
    nlinarith
  have hgap := supply_gap_lt_one
    (tail := tail) (head := head)
    (I := I) hm hq hopen S
  have hinteger_lt :
      (((∑ v ∈ S, lowerSupply tail head I v) +
          shiftedSum : ℤ) : ℝ) < (k + 1 : ℤ) := by
    push_cast
    push_cast at hgap hshifted_bound
    nlinarith
  have hinteger :
      (∑ v ∈ S, lowerSupply tail head I v) +
          shiftedSum ≤ k := by
    have hinteger_strict :
        (∑ v ∈ S, lowerSupply tail head I v) +
            shiftedSum < k + 1 := by
      exact_mod_cast hinteger_lt
    omega
  have hsum_identity :
      (∑ a ∈ inCut tail head S, X.undiscountedLower a) -
          (((inCut tail head S).filter fun a =>
              1 ≤ X.undiscountedLower a).card : ℤ) =
        shiftedSum := by
    dsimp [shiftedSum]
    exact sum_shiftedLower_eq_lower_sub_positiveEntries X S
  unfold baselineDeficit
  have hpartition :=
    thinExits_union_midExits X S hfinite
  have hcards :
      ((thinExits X S).card : ℤ) +
          ((midExits X S).card : ℤ) = k := by
    dsimp [k]
    have hcardsNat :
        (thinExits X S).card + (midExits X S).card =
          (outCut tail head S).card := by
      rw [← Finset.card_union_of_disjoint
        (thinExits_disjoint_midExits X S), hpartition]
    exact_mod_cast hcardsNat
  omega

/-- Optional unit upper bound on every thin or mid arc. -/
noncomputable def shiftedResidualUpper
    (X : K3FractionalFlow tail head I) : A → ExtendedUpper :=
  simultaneousCapUpper X 1 1

/-- The path-independent residual system furnished by ENTRY-COUNT. -/
def ShiftedResidualFeasible
    (X : K3FractionalFlow tail head I) (nu : A → ℤ) : Prop :=
  ExtendedBoundedTransshipment tail head
    (shiftedLower X) (shiftedResidualUpper X)
    (lowerSupply tail head I) nu

/-- ENTRY-COUNT is exactly the Hoffman cut condition for the
path-independent shifted residual box. -/
theorem shiftedResidual_cut
    (X : K3FractionalFlow tail head I)
    (hdec : ∀ i,
      PathDecomposition tail head I.source (I.terminal i)
        (I.demand i) (X.commodity i))
    (hm : I.m = 1) (hq : I.q = 1)
    (hopen : I.OpenRegime) :
    ExtendedHoffmanCutCondition tail head
      (shiftedLower X) (shiftedResidualUpper X)
      (lowerSupply tail head I) := by
  classical
  intro S
  by_cases hinfinite :
      ∃ a ∈ outCut tail head S, ¬X.Thin a ∧ ¬X.Mid a
  · left
    obtain ⟨a, ha, hthin, hmid⟩ := hinfinite
    exact ⟨a, ha, by
      simp [shiftedResidualUpper, simultaneousCapUpper,
        hthin, hmid]⟩
  · right
    have hfinite : FiniteCap X S := by
      intro a ha
      by_cases hthin : X.Thin a
      · exact Or.inl hthin
      · right
        by_contra hmid
        exact hinfinite ⟨a, ha, hthin, hmid⟩
    have hentry :=
      baselineDeficit_le_positiveEntries
        X hdec hm hq hopen S hfinite
    have hsum :=
      sum_shiftedLower_eq_lower_sub_positiveEntries X S
    have hpartition :=
      thinExits_union_midExits X S hfinite
    have hcardsNat :
        (thinExits X S).card + (midExits X S).card =
          (outCut tail head S).card := by
      rw [← Finset.card_union_of_disjoint
        (thinExits_disjoint_midExits X S), hpartition]
    have hcards :
        ((thinExits X S).card : ℤ) +
            ((midExits X S).card : ℤ) =
          ((outCut tail head S).card : ℤ) := by
      exact_mod_cast hcardsNat
    rw [show
      (∑ a ∈ outCut tail head S,
          (shiftedResidualUpper X a).getD 0) =
          ((outCut tail head S).card : ℤ) by
          unfold shiftedResidualUpper
          rw [simultaneousCapUpper_sum X 1 1 S hfinite]
          simpa using hcards]
    unfold baselineDeficit at hentry
    omega

/-- The shifted residual box is pointwise valid. -/
theorem shiftedResidual_boundsValid
    (X : K3FractionalFlow tail head I)
    (hdec : ∀ i,
      PathDecomposition tail head I.source (I.terminal i)
        (I.demand i) (X.commodity i)) :
    ExtendedBoundsValid
      (shiftedLower X) (shiftedResidualUpper X) := by
  have horiginal :=
    simultaneousCap_boundsValid X hdec 1 1
      (by norm_num) (by norm_num)
  intro a
  refine ⟨shiftedLower_nonneg X a, ?_⟩
  intro u hu
  have hshift_le :
      shiftedLower X a ≤ X.undiscountedLower a := by
    have hnonneg := X.undiscountedLower_nonneg a
    unfold shiftedLower
    omega
  exact hshift_le.trans ((horiginal a).2 u (by
    simpa [shiftedResidualUpper] using hu))

/-- **Shifted residual feasibility.** There is an integral two-unit
`s`--`{t₁,t₂}` residual flow covering `(L-1)⁺` and using every thin or
mid arc at most once.

The missing Q2 step is to choose such a residual jointly with one
`s`--`t₃` path covering the remaining unit on every deficient arc. -/
theorem shiftedResidual_exists
    (X : K3FractionalFlow tail head I)
    (hdec : ∀ i,
      PathDecomposition tail head I.source (I.terminal i)
        (I.demand i) (X.commodity i))
    (hm : I.m = 1) (hq : I.q = 1)
    (hopen : I.OpenRegime) :
    ∃ nu : A → ℤ, ShiftedResidualFeasible X nu := by
  exact extendedBoundedTransshipment_of_cut tail head
    (shiftedResidual_boundsValid X hdec)
    (lowerSupply_sum_zero
      (tail := tail) (head := head) (I := I))
    (shiftedResidual_cut X hdec hm hq hopen)

end Msverify.K3.Q2.EntryCount

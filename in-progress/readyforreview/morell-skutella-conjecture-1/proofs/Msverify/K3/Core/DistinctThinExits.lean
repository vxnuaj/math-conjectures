/-
# DistinctThinExits.lean — Stage 3 / K24

This file formalizes every placement clause stated in the paper version of
the distinct-thin-exit lemma.  The open-regime premise remains explicit
where strict `d₂>d₃` is needed.
-/
import Msverify.K3.Core.AcyclicityShield
import Msverify.K3.Core.FinalCap

namespace Msverify

open K3Instance K3FractionalFlow

variable {V A : Type*} [Fintype V] [Fintype A]
variable [DecidableEq V] [DecidableEq A]
variable {tail head : A → V}
variable {I : K3Instance tail head}

/-- Aggregate mass leaving a source-containing set dominates the total
demand of terminals outside that set. -/
theorem K3FractionalFlow.outsideDemand_le_outCut_sum
    (X : K3FractionalFlow tail head I)
    (S : Finset V)
    (hs : I.source ∈ S) :
    outsideDemand I S ≤
      ∑ a ∈ outCut tail head S, X.aggregate a := by
  have hcross := crossing_identity tail head X.aggregate S
  have hdiv :
      (∑ v ∈ S, div tail head X.aggregate v) =
        outsideDemand I S := by
    calc
      (∑ v ∈ S, div tail head X.aggregate v) =
          ∑ v ∈ S,
            multiflowBalance I.source I.terminal I.demand v := by
        apply Finset.sum_congr rfl
        intro v _
        exact (X.isFractional tail head).2 v
      _ = outsideDemand I S :=
        sum_multiflowBalance_of_source_mem S hs
  have hinNonneg :
      0 ≤ ∑ a ∈ inCut tail head S, X.aggregate a :=
    Finset.sum_nonneg fun a _ => (X.isFractional tail head).1 a
  rw [hdiv] at hcross
  linarith

/-- If all exits are thin and some positive terminal demand must leave,
then that demand is strictly below `|δ⁺(S)| d₃`. -/
theorem K3FractionalFlow.outsideDemand_lt_thinExitCapacity
    (X : K3FractionalFlow tail head I)
    (S : Finset V)
    (hs : I.source ∈ S)
    (hthin : ∀ a ∈ outCut tail head S, X.Thin a)
    (hpositive : 0 < outsideDemand I S) :
    outsideDemand I S <
      ((outCut tail head S).card : ℝ) * I.d3 := by
  have hout :
      (outCut tail head S).Nonempty := by
    by_contra hnot
    have hempty :
        outCut tail head S = ∅ :=
      Finset.not_nonempty_iff_eq_empty.mp hnot
    have hmass := X.outsideDemand_le_outCut_sum S hs
    rw [hempty] at hmass
    simp at hmass
    linarith
  exact
    (X.outsideDemand_le_outCut_sum S hs).trans_lt
      (X.sum_aggregate_lt_card_mul_d3
        (outCut tail head S) hout hthin)

/-- The open regime gives the strict middle/smallest demand separation
used by the two-outside and one-outside clauses. -/
theorem K3Instance.d3_lt_d2_of_open
    (I : K3Instance tail head)
    (hopen : I.OpenRegime) :
    I.d3 < I.d2 := by
  have hrho : 0 < I.d2 - I.c := by
    simpa [K3Instance.OpenRegime, K3Instance.rho2,
      K3Instance.c] using hopen
  have hdc : I.d3 ≤ I.c := by
    simpa [K3Instance.d3, K3Instance.c, K3Instance.e3] using
      I.e3_le_e2
  linarith

/-- **K24 / DC, all three terminals outside.** -/
theorem distinctThinExits_all_three_outside
    (X : K3FractionalFlow tail head I)
    (S : Finset V)
    (hs : I.source ∈ S)
    (ht : ∀ i, I.terminal i ∉ S)
    (hthin : ∀ a ∈ outCut tail head S, X.Thin a) :
    4 ≤ (outCut tail head S).card := by
  have houtside :
      outsideDemand I S = I.d1 + I.d2 + I.d3 := by
    unfold outsideDemand
    rw [Fin.sum_univ_three]
    simp [ht 0, ht 1, ht 2, K3Instance.d1,
      K3Instance.d2, K3Instance.d3]
  have hpositive : 0 < outsideDemand I S := by
    rw [houtside]
    nlinarith [I.d1_pos, I.d2_pos, I.d3_pos]
  have hcapacity :=
    X.outsideDemand_lt_thinExitCapacity S hs hthin hpositive
  have hlower :
      3 * I.d3 ≤ outsideDemand I S := by
    rw [houtside]
    nlinarith [I.d3_le_d2, I.d2_le_d1]
  by_contra hnot
  have hk :
      (outCut tail head S).card ≤ 3 := by omega
  have hkReal :
      ((outCut tail head S).card : ℝ) ≤ 3 := by
    exact_mod_cast hk
  have hmul :
      ((outCut tail head S).card : ℝ) * I.d3 ≤
        3 * I.d3 :=
    mul_le_mul_of_nonneg_right hkReal I.d3_pos.le
  linarith

/-- **K24 / DC, two specified terminals outside.**  This stronger
pairwise form immediately implies the paper's exactly-two-outside clause. -/
theorem distinctThinExits_two_outside
    (X : K3FractionalFlow tail head I)
    (hopen : I.OpenRegime)
    (S : Finset V)
    (hs : I.source ∈ S)
    (hpair :
      (I.terminal 0 ∉ S ∧ I.terminal 1 ∉ S) ∨
      (I.terminal 0 ∉ S ∧ I.terminal 2 ∉ S) ∨
      (I.terminal 1 ∉ S ∧ I.terminal 2 ∉ S))
    (hthin : ∀ a ∈ outCut tail head S, X.Thin a) :
    3 ≤ (outCut tail head S).card := by
  have hd23 := I.d3_lt_d2_of_open hopen
  have hd23' : I.demand 2 < I.demand 1 := hd23
  have hd12' : I.demand 1 ≤ I.demand 0 := I.d2_le_d1
  have hd0pos := I.demand_pos 0
  have hd1pos := I.demand_pos 1
  have hd2pos := I.demand_pos 2
  have hlower :
      2 * I.d3 < outsideDemand I S := by
    rcases hpair with h01 | h02 | h12
    · unfold outsideDemand
      rw [Fin.sum_univ_three]
      simp [h01.1, h01.2, K3Instance.d1,
        K3Instance.d2, K3Instance.d3]
      by_cases h2 : I.terminal 2 ∈ S
      · simp [h2]
        nlinarith
      · simp [h2]
        nlinarith
    · unfold outsideDemand
      rw [Fin.sum_univ_three]
      simp [h02.1, h02.2, K3Instance.d1,
        K3Instance.d2, K3Instance.d3]
      by_cases h1 : I.terminal 1 ∈ S
      · simp [h1]
        nlinarith
      · simp [h1]
        nlinarith
    · unfold outsideDemand
      rw [Fin.sum_univ_three]
      simp [h12.1, h12.2, K3Instance.d1,
        K3Instance.d2, K3Instance.d3]
      by_cases h0 : I.terminal 0 ∈ S
      · simp [h0]
        nlinarith
      · simp [h0]
        nlinarith
  have hpositive : 0 < outsideDemand I S := by
    nlinarith [I.d3_pos]
  have hcapacity :=
    X.outsideDemand_lt_thinExitCapacity S hs hthin hpositive
  by_contra hnot
  have hk :
      (outCut tail head S).card ≤ 2 := by omega
  have hkReal :
      ((outCut tail head S).card : ℝ) ≤ 2 := by
    exact_mod_cast hk
  have hmul :
      ((outCut tail head S).card : ℝ) * I.d3 ≤
        2 * I.d3 :=
    mul_le_mul_of_nonneg_right hkReal I.d3_pos.le
  linarith

/-- **K24 / DC, one large or middle terminal outside.**  This is the
additional one-terminal clause stated in the paper manuscript. -/
theorem distinctThinExits_first_or_second_outside
    (X : K3FractionalFlow tail head I)
    (hopen : I.OpenRegime)
    (S : Finset V)
    (hs : I.source ∈ S)
    (ht : I.terminal 0 ∉ S ∨ I.terminal 1 ∉ S)
    (hthin : ∀ a ∈ outCut tail head S, X.Thin a) :
    2 ≤ (outCut tail head S).card := by
  have hd23 := I.d3_lt_d2_of_open hopen
  have hd23' : I.demand 2 < I.demand 1 := hd23
  have hd12' : I.demand 1 ≤ I.demand 0 := I.d2_le_d1
  have hd0pos := I.demand_pos 0
  have hd1pos := I.demand_pos 1
  have hd2pos := I.demand_pos 2
  have hlower :
      I.d3 < outsideDemand I S := by
    rcases ht with h0 | h1
    · unfold outsideDemand
      rw [Fin.sum_univ_three]
      simp [h0, K3Instance.d1, K3Instance.d2,
        K3Instance.d3]
      by_cases ht1 : I.terminal 1 ∈ S <;>
        by_cases ht2 : I.terminal 2 ∈ S <;>
        simp [ht1, ht2] <;>
        nlinarith
    · unfold outsideDemand
      rw [Fin.sum_univ_three]
      simp [h1, K3Instance.d1, K3Instance.d2,
        K3Instance.d3]
      by_cases ht0 : I.terminal 0 ∈ S <;>
        by_cases ht2 : I.terminal 2 ∈ S <;>
        simp [ht0, ht2] <;>
        nlinarith
  have hpositive : 0 < outsideDemand I S :=
    I.d3_pos.trans hlower
  have hcapacity :=
    X.outsideDemand_lt_thinExitCapacity S hs hthin hpositive
  by_contra hnot
  have hk :
      (outCut tail head S).card ≤ 1 := by omega
  have hkReal :
      ((outCut tail head S).card : ℝ) ≤ 1 := by
    exact_mod_cast hk
  have hmul :
      ((outCut tail head S).card : ℝ) * I.d3 ≤ I.d3 := by
    nlinarith [mul_le_mul_of_nonneg_right hkReal I.d3_pos.le]
  linarith

end Msverify

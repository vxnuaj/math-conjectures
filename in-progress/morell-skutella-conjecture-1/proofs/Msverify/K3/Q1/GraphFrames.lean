/-
# GraphFrames.lean — normalized PRE and conservation for Q1

This file proves the graph-level frame identities used by both halves of
Lemma OM.  They are consequences of the three commodity PRE statements
and exact flow conservation; terminal membership is never suppressed.
-/
import Msverify.K3.Q1.S2XGraph

namespace Msverify

open K3Instance K3FractionalFlow

variable {V A : Type*} [Fintype V] [Fintype A]
variable [DecidableEq V] [DecidableEq A]
variable {tail head : A → V}
variable {I : K3Instance tail head}

namespace K3.Q1

theorem q1Mass3_eq_normalized
    (X : K3FractionalFlow tail head I)
    (hm : I.m = 1) :
    X.q1Mass3 = X.normalized 2 := by
  funext a
  unfold K3FractionalFlow.q1Mass3
    K3FractionalFlow.normalized
  have hd3 : I.demand 2 = I.c := by
    change I.d3 = I.c
    exact (I.c_eq_d3_of_m_eq_one hm).symm
  rw [hd3]

theorem q1TotalMass_as_scaled_sum
    (X : K3FractionalFlow tail head I) :
    X.q1TotalMass =
      fun a =>
        (1 / I.c) *
          ((X.commodity 0 a + X.commodity 1 a) +
            X.commodity 2 a) := by
  funext a
  unfold K3FractionalFlow.q1TotalMass
    K3FractionalFlow.aggregate
  simp only [Fin.sum_univ_three]
  field_simp [ne_of_gt I.e2_pos]

theorem q1Mass3_prefix_crossing
    (X : K3FractionalFlow tail head I)
    (hm : I.m = 1)
    {position : A → ℕ}
    (hpre :
      ∀ i S τ,
        OrderedPrefixCrossingAt tail head
          I.source (I.demand i) (X.commodity i)
          position S τ)
    (S : Finset V) (τ : ℕ) :
    OrderedPrefixCrossingAt tail head
      I.source 1 X.q1Mass3 position S τ := by
  have hscaled :=
    OrderedCut.orderedPrefixCrossingAt_smul
      (tail := tail) (head := head)
      (r := 1 / I.c)
      (one_div_nonneg.mpr I.e2_pos.le) (hpre 2 S τ)
  have hd3 : I.demand 2 = I.c := by
    change I.d3 = I.c
    exact (I.c_eq_d3_of_m_eq_one hm).symm
  rw [hd3] at hscaled
  have hcne : I.c ≠ 0 := ne_of_gt I.e2_pos
  have hflow :
      (fun a => (1 / I.c) * X.commodity 2 a) =
        X.q1Mass3 := by
    funext a
    unfold K3FractionalFlow.q1Mass3
    field_simp [hcne]
  rw [hflow] at hscaled
  simpa [hcne] using hscaled

theorem q1TotalMass_prefix_crossing
    (X : K3FractionalFlow tail head I)
    (hm : I.m = 1) (hq : I.q = 1)
    (hopen : I.OpenRegime)
    {position : A → ℕ}
    (hpre :
      ∀ i S τ,
        OrderedPrefixCrossingAt tail head
          I.source (I.demand i) (X.commodity i)
          position S τ)
    (S : Finset V) (τ : ℕ) :
    OrderedPrefixCrossingAt tail head
      I.source (I.q1Parameters hm hq hopen).C
        X.q1TotalMass position S τ := by
  have h01 :=
    OrderedCut.orderedPrefixCrossingAt_add
      (tail := tail) (head := head)
      (hpre 0 S τ) (hpre 1 S τ)
  have h012 :=
    OrderedCut.orderedPrefixCrossingAt_add
      (tail := tail) (head := head)
      h01 (hpre 2 S τ)
  have hscaled :=
    OrderedCut.orderedPrefixCrossingAt_smul
      (tail := tail) (head := head)
      (r := 1 / I.c)
      (one_div_nonneg.mpr I.e2_pos.le) h012
  have hflow :
      (fun a =>
        (1 / I.c) *
          ((X.commodity 0 a + X.commodity 1 a) +
            X.commodity 2 a)) =
        X.q1TotalMass :=
    (q1TotalMass_as_scaled_sum X).symm
  have hd1 : I.demand 0 = I.c + I.rho1 := by
    change I.d1 = I.c + I.rho1
    exact I.d1_eq_c_add_rho1_of_q_eq_one hq
  have hd2 : I.demand 1 = I.c + I.rho2 := by
    change I.d2 = I.c + I.rho2
    exact I.d2_eq_c_add_rho2
  have hd3 : I.demand 2 = I.c := by
    change I.d3 = I.c
    exact (I.c_eq_d3_of_m_eq_one hm).symm
  have hcne : I.c ≠ 0 := ne_of_gt I.e2_pos
  have hvalue :
      (1 / I.c) *
          ((I.demand 0 + I.demand 1) + I.demand 2) =
        (I.q1Parameters hm hq hopen).C := by
    rw [hd1, hd2, hd3]
    simp only [Parameters.C, K3Instance.q1Parameters_alpha,
      K3Instance.q1Parameters_beta]
    field_simp [hcne]
    ring
  rw [hflow, hvalue] at hscaled
  exact hscaled

theorem q1Mass3_signed_global
    (X : K3FractionalFlow tail head I)
    (hm : I.m = 1)
    {position : A → ℕ} (S : Finset V)
    (order : OrderedCut
      (tail := tail) (head := head) position S) :
    OrderedCut.signedSum
        (tail := tail) (head := head)
        X.q1Mass3 S order.arcs =
      (if I.terminal 2 ∈ S then 1 else 0) -
        if I.source ∈ S then 1 else 0 := by
  rw [q1Mass3_eq_normalized X hm]
  exact order.signedSum_of_endpoint_balance
    (X.div_normalized 2)

theorem q1TotalMass_signed_global
    (X : K3FractionalFlow tail head I)
    (hm : I.m = 1) (hq : I.q = 1)
    (hopen : I.OpenRegime)
    {position : A → ℕ} (S : Finset V)
    (order : OrderedCut
      (tail := tail) (head := head) position S) :
    OrderedCut.signedSum
        (tail := tail) (head := head)
        X.q1TotalMass S order.arcs =
      terminalWeight (I.q1Parameters hm hq hopen)
          (decide (I.terminal 0 ∈ S))
          (decide (I.terminal 1 ∈ S))
          (decide (I.terminal 2 ∈ S)) -
        sourceLevel (I.q1Parameters hm hq hopen)
          (decide (I.source ∈ S)) := by
  let flowSum : A → ℝ :=
    fun a =>
      (X.commodity 0 a + X.commodity 1 a) +
        X.commodity 2 a
  have h0 :=
    order.signedSum_of_endpoint_balance
      (X.divergence 0)
  have h1 :=
    order.signedSum_of_endpoint_balance
      (X.divergence 1)
  have h2 :=
    order.signedSum_of_endpoint_balance
      (X.divergence 2)
  have hsum :
      OrderedCut.signedSum
          (tail := tail) (head := head)
          flowSum S order.arcs =
        OrderedCut.signedSum
            (tail := tail) (head := head)
            (X.commodity 0) S order.arcs +
          OrderedCut.signedSum
            (tail := tail) (head := head)
            (X.commodity 1) S order.arcs +
          OrderedCut.signedSum
            (tail := tail) (head := head)
            (X.commodity 2) S order.arcs := by
    unfold flowSum
    rw [OrderedCut.signedSum_add,
      OrderedCut.signedSum_add]
  have hnormalized :
      OrderedCut.signedSum
          (tail := tail) (head := head)
          X.q1TotalMass S order.arcs =
        (1 / I.c) *
          OrderedCut.signedSum
            (tail := tail) (head := head)
            flowSum S order.arcs := by
    rw [q1TotalMass_as_scaled_sum X]
    exact OrderedCut.signedSum_smul
      (tail := tail) (head := head)
      (1 / I.c) flowSum S order.arcs
  rw [hnormalized, hsum, h0, h1, h2]
  have hd1 : I.demand 0 = I.c + I.rho1 := by
    change I.d1 = I.c + I.rho1
    exact I.d1_eq_c_add_rho1_of_q_eq_one hq
  have hd2 : I.demand 1 = I.c + I.rho2 := by
    change I.d2 = I.c + I.rho2
    exact I.d2_eq_c_add_rho2
  have hd3 : I.demand 2 = I.c := by
    change I.d3 = I.c
    exact (I.c_eq_d3_of_m_eq_one hm).symm
  have hcne : I.c ≠ 0 := ne_of_gt I.e2_pos
  have hcinv : I.c * I.c⁻¹ = 1 :=
    mul_inv_cancel₀ hcne
  have hinvc : I.c⁻¹ * I.c = 1 :=
    inv_mul_cancel₀ hcne
  rw [hd1, hd2, hd3]
  by_cases hs : I.source ∈ S <;>
    by_cases ht1 : I.terminal 0 ∈ S <;>
    by_cases ht2 : I.terminal 1 ∈ S <;>
    by_cases ht3 : I.terminal 2 ∈ S <;>
    simp [hs, ht1, ht2, ht3, terminalWeight,
      sourceLevel, Parameters.C,
      K3Instance.q1Parameters_alpha,
      K3Instance.q1Parameters_beta] <;>
    field_simp [hcne] <;>
    ring

end K3.Q1

end Msverify

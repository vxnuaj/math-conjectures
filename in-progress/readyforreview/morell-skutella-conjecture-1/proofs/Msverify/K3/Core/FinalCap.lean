/-
# FinalCap.lean — Stage 3 / K20

This file formalizes the complete graph-level FINAL-CAP theorem.  The
optional upper bound is one exactly on thin arcs and infinity elsewhere.
The proof verifies the extended Gale--Hoffman inequality for every vertex
set, with the four source/regime cases kept separate.
-/
import Msverify.K3.Core.SingleCap

namespace Msverify

open K3Instance K3FractionalFlow

variable {V A : Type*} [Fintype V] [Fintype A]
variable [DecidableEq V] [DecidableEq A]
variable {tail head : A → V}
variable {I : K3Instance tail head}

/-- The FINAL-CAP upper bound: one on a thin arc and `+∞` otherwise. -/
noncomputable def thinUpper
    (X : K3FractionalFlow tail head I) (a : A) : ExtendedUpper := by
  classical
  exact if X.Thin a then some 1 else none

/-- Exact lower-system supply on an arbitrary finite vertex set. -/
theorem lowerSupply_sum
    (S : Finset V) :
    (∑ v ∈ S, lowerSupply tail head I v) =
      (if I.source ∈ S then I.q + 1 else 0) -
        (if I.terminal 0 ∈ S then I.q else 0) -
        (if I.terminal 1 ∈ S then 1 else 0) := by
  classical
  unfold lowerSupply
  simp_rw [Finset.sum_sub_distrib]
  rw [Finset.sum_ite_eq', Finset.sum_ite_eq',
    Finset.sum_ite_eq']

/-- Exact absorbed supply on an arbitrary finite vertex set. -/
theorem absorbedSupply_sum
    (S : Finset V) :
    (∑ v ∈ S, absorbedSupply tail head I v) =
      (if I.source ∈ S then I.q + 2 else 0) -
        (if I.terminal 0 ∈ S then I.q else 0) -
        (if I.terminal 1 ∈ S then 1 else 0) -
        (if I.terminal 2 ∈ S then 1 else 0) := by
  classical
  unfold absorbedSupply
  simp_rw [Finset.sum_sub_distrib]
  rw [Finset.sum_ite_eq', Finset.sum_ite_eq',
    Finset.sum_ite_eq', Finset.sum_ite_eq']

/-- Exact aggregate-load crossing identity with all terminal placements
shown by indicators. -/
theorem K3FractionalFlow.aggregate_cut_identity
    (X : K3FractionalFlow tail head I)
    (S : Finset V) :
    (∑ a ∈ outCut tail head S, X.aggregate a) -
        (∑ a ∈ inCut tail head S, X.aggregate a) =
      (if I.source ∈ S then I.d1 + I.d2 + I.d3 else 0) -
        (if I.terminal 0 ∈ S then I.d1 else 0) -
        (if I.terminal 1 ∈ S then I.d2 else 0) -
        (if I.terminal 2 ∈ S then I.d3 else 0) := by
  classical
  rw [← crossing_identity tail head X.aggregate S]
  calc
    (∑ v ∈ S, div tail head X.aggregate v) =
        ∑ v ∈ S,
          multiflowBalance I.source I.terminal I.demand v := by
      apply Finset.sum_congr rfl
      intro v _
      exact (X.isFractional tail head).2 v
    _ = _ := by
      unfold multiflowBalance
      simp_rw [Fin.sum_univ_three, Finset.sum_add_distrib]
      rw [sum_realEndpointBalance, sum_realEndpointBalance,
        sum_realEndpointBalance]
      unfold K3Instance.d1 K3Instance.d2 K3Instance.d3
      split_ifs <;> ring

/-- The aggregate crossing identity split into the rounded carrier supply
and the three residual endpoint balances. -/
theorem K3FractionalFlow.aggregate_cut_eq_lower_residuals
    (X : K3FractionalFlow tail head I)
    (S : Finset V) :
    (∑ a ∈ outCut tail head S, X.aggregate a) -
        (∑ a ∈ inCut tail head S, X.aggregate a) =
      I.c * (∑ v ∈ S, lowerSupply tail head I v : ℤ) +
        I.rho1 *
          ((if I.source ∈ S then 1 else 0) -
            (if I.terminal 0 ∈ S then 1 else 0)) +
        I.rho2 *
          ((if I.source ∈ S then 1 else 0) -
            (if I.terminal 1 ∈ S then 1 else 0)) +
        I.d3 *
          ((if I.source ∈ S then 1 else 0) -
            (if I.terminal 2 ∈ S then 1 else 0)) := by
  rw [X.aggregate_cut_identity S, lowerSupply_sum]
  unfold K3Instance.rho1 K3Instance.rho2 K3Instance.e1
    K3Instance.c K3Instance.d1 K3Instance.d2
  split_ifs <;> push_cast <;> ring

/-- In the `m=1` regime, absorption moves the entire third demand into the
integer carrier supply. -/
theorem K3FractionalFlow.aggregate_cut_eq_absorbed_residuals
    (X : K3FractionalFlow tail head I)
    (hm : I.m = 1)
    (S : Finset V) :
    (∑ a ∈ outCut tail head S, X.aggregate a) -
        (∑ a ∈ inCut tail head S, X.aggregate a) =
      I.c * (∑ v ∈ S, absorbedSupply tail head I v : ℤ) +
        I.rho1 *
          ((if I.source ∈ S then 1 else 0) -
            (if I.terminal 0 ∈ S then 1 else 0)) +
        I.rho2 *
          ((if I.source ∈ S then 1 else 0) -
            (if I.terminal 1 ∈ S then 1 else 0)) := by
  rw [X.aggregate_cut_identity S, absorbedSupply_sum]
  have he2Eq : I.e2 = I.d3 := by
    unfold K3Instance.e2
    rw [hm]
    norm_num
  unfold K3Instance.rho1 K3Instance.rho2 K3Instance.e1
    K3Instance.c K3Instance.d1 K3Instance.d2
  rw [he2Eq]
  split_ifs <;> push_cast <;> ring

/-- A positive lower-support sum satisfies the sharpened AL.6 estimate.
The subtraction of the first residual is essential in the source-outside
cases of FINAL-CAP. -/
theorem K3FractionalFlow.c_mul_sum_undiscountedLower_lt_sharp
    (X : K3FractionalFlow tail head I)
    (hdec : ∀ i,
      PathDecomposition tail head I.source (I.terminal i)
        (I.demand i) (X.commodity i))
    (E : Finset A)
    (hsupport : ∃ a ∈ E, X.undiscountedLower a ≠ 0) :
    I.c * ((∑ a ∈ E, X.undiscountedLower a : ℤ) : ℝ) <
      (∑ a ∈ E, X.aggregate a) -
        I.rho1 * ∑ a ∈ E, X.normalized 0 a := by
  have hcert := k3_window_certificate X hdec
  have hpoint :
      ∀ a ∈ E,
        I.c * (X.undiscountedLower a : ℝ) ≤
          X.aggregate a - I.rho1 * X.normalized 0 a := by
    intro a _
    by_cases hzero : X.undiscountedLower a = 0
    · rw [hzero]
      norm_num
      exact hcert.demand1_component a
    · have hstrict := (hcert.lower_support a hzero).2.2.2
      have hc := I.e2_pos
      have :=
        (lt_div_iff₀ hc).mp hstrict
      exact le_of_lt (by
        simpa [K3Instance.c, mul_comm] using this)
  obtain ⟨a, haE, ha⟩ := hsupport
  have hstrictPoint :
      I.c * (X.undiscountedLower a : ℝ) <
        X.aggregate a - I.rho1 * X.normalized 0 a := by
    have hstrict := (hcert.lower_support a ha).2.2.2
    have :=
      (lt_div_iff₀ I.e2_pos).mp hstrict
    simpa [K3Instance.c, mul_comm] using this
  have hsum :
      (∑ a ∈ E, I.c * (X.undiscountedLower a : ℝ)) <
        ∑ a ∈ E,
          (X.aggregate a - I.rho1 * X.normalized 0 a) := by
    exact Finset.sum_lt_sum hpoint ⟨a, haE, hstrictPoint⟩
  calc
    I.c * ((∑ a ∈ E, X.undiscountedLower a : ℤ) : ℝ) =
        ∑ a ∈ E, I.c * (X.undiscountedLower a : ℝ) := by
      push_cast
      rw [Finset.mul_sum]
    _ < ∑ a ∈ E,
        (X.aggregate a - I.rho1 * X.normalized 0 a) := hsum
    _ = (∑ a ∈ E, X.aggregate a) -
        I.rho1 * ∑ a ∈ E, X.normalized 0 a := by
      rw [Finset.sum_sub_distrib, Finset.mul_sum]

/-- If the common source is outside a set, normalized commodity-one inflow
dominates the terminal-inside indicator. -/
theorem K3FractionalFlow.normalizedFirst_inCut_ge_indicator
    (X : K3FractionalFlow tail head I)
    (S : Finset V)
    (hs : I.source ∉ S) :
    (if I.terminal 0 ∈ S then (1 : ℝ) else 0) ≤
      ∑ a ∈ inCut tail head S, X.normalized 0 a := by
  have hcross := crossing_identity tail head (X.normalized 0) S
  have hdiv :
      (∑ v ∈ S, div tail head (X.normalized 0) v) =
        -if I.terminal 0 ∈ S then (1 : ℝ) else 0 := by
    calc
      (∑ v ∈ S, div tail head (X.normalized 0) v) =
          ∑ v ∈ S,
            realEndpointBalance I.source (I.terminal 0) 1 v := by
        apply Finset.sum_congr rfl
        intro v _
        exact X.div_normalized 0 v
      _ = _ := by
        rw [sum_realEndpointBalance]
        simp [hs]
  have houtNonneg :
      0 ≤ ∑ a ∈ outCut tail head S, X.normalized 0 a :=
    Finset.sum_nonneg fun a _ => X.normalized_nonneg 0 a
  rw [hdiv] at hcross
  linarith

/-- A nonempty finite set of thin arcs has total fractional load strictly
below its cardinality times `d₃`. -/
theorem K3FractionalFlow.sum_aggregate_lt_card_mul_d3
    (X : K3FractionalFlow tail head I)
    (E : Finset A)
    (hnonempty : E.Nonempty)
    (hthin : ∀ a ∈ E, X.Thin a) :
    (∑ a ∈ E, X.aggregate a) < (E.card : ℝ) * I.d3 := by
  calc
    (∑ a ∈ E, X.aggregate a) <
        ∑ _a ∈ E, I.d3 := by
      apply Finset.sum_lt_sum
      · intro a ha
        exact le_of_lt (hthin a ha)
      · obtain ⟨a, ha⟩ := hnonempty
        exact ⟨a, ha, hthin a ha⟩
    _ = (E.card : ℝ) * I.d3 := by simp

/-- On a set consisting entirely of thin arcs, the finite upper-capacity
sum is exactly its cardinality. -/
theorem thinUpper_sum_eq_card
    (X : K3FractionalFlow tail head I)
    (E : Finset A)
    (hthin : ∀ a ∈ E, X.Thin a) :
    (∑ a ∈ E, (thinUpper X a).getD 0) = (E.card : ℤ) := by
  classical
  calc
    (∑ a ∈ E, (thinUpper X a).getD 0) =
        ∑ _a ∈ E, (1 : ℤ) := by
      apply Finset.sum_congr rfl
      intro a ha
      simp [thinUpper, hthin a ha]
    _ = (E.card : ℤ) := by simp

/-- Thin arcs have compatible lower and upper FINAL-CAP bounds. -/
theorem thinUpper_boundsValid
    (X : K3FractionalFlow tail head I)
    (hdec : ∀ i,
      PathDecomposition tail head I.source (I.terminal i)
        (I.demand i) (X.commodity i)) :
    ExtendedBoundsValid X.undiscountedLower (thinUpper X) := by
  classical
  intro a
  refine ⟨X.undiscountedLower_nonneg a, ?_⟩
  intro u hu
  by_cases hthin : X.Thin a
  · have hzero :=
      (k3_window_certificate X hdec).thin_lower_zero a hthin
    simp [thinUpper, hthin] at hu
    subst u
    omega
  · simp [thinUpper, hthin] at hu

/-- With the source inside, the rounded lower supply contributes no more
than the aggregate cut difference. -/
theorem K3FractionalFlow.c_mul_lowerSupply_le_cut_of_source_mem
    (X : K3FractionalFlow tail head I)
    (S : Finset V)
    (hs : I.source ∈ S) :
    I.c * (∑ v ∈ S, lowerSupply tail head I v : ℤ) ≤
      (∑ a ∈ outCut tail head S, X.aggregate a) -
        ∑ a ∈ inCut tail head S, X.aggregate a := by
  have hcross := X.aggregate_cut_eq_lower_residuals S
  rw [if_pos hs] at hcross
  have h0 :
      0 ≤ (1 - (if I.terminal 0 ∈ S then 1 else 0) : ℝ) := by
    split_ifs <;> norm_num
  have h1 :
      0 ≤ (1 - (if I.terminal 1 ∈ S then 1 else 0) : ℝ) := by
    split_ifs <;> norm_num
  have h2 :
      0 ≤ (1 - (if I.terminal 2 ∈ S then 1 else 0) : ℝ) := by
    split_ifs <;> norm_num
  nlinarith [
    mul_nonneg I.rho1_nonneg h0,
    mul_nonneg I.rho2_nonneg h1,
    mul_nonneg I.d3_pos.le h2]

/-- Exact source-outside expansion for the ordinary lower supply. -/
theorem K3FractionalFlow.inCut_aggregate_eq_lower_source_out
    (X : K3FractionalFlow tail head I)
    (S : Finset V)
    (hs : I.source ∉ S) :
    (∑ a ∈ inCut tail head S, X.aggregate a) =
      (∑ a ∈ outCut tail head S, X.aggregate a) -
        I.c * (∑ v ∈ S, lowerSupply tail head I v : ℤ) +
        I.rho1 * (if I.terminal 0 ∈ S then 1 else 0) +
        I.rho2 * (if I.terminal 1 ∈ S then 1 else 0) +
        I.d3 * (if I.terminal 2 ∈ S then 1 else 0) := by
  have hcross := X.aggregate_cut_eq_lower_residuals S
  rw [if_neg hs] at hcross
  split_ifs at hcross ⊢ <;> linarith

/-- With the source inside, the absorbed supply contributes no more than
the aggregate cut difference in the `m=1` regime. -/
theorem K3FractionalFlow.c_mul_absorbedSupply_le_cut_of_source_mem
    (X : K3FractionalFlow tail head I)
    (hm : I.m = 1)
    (S : Finset V)
    (hs : I.source ∈ S) :
    I.c * (∑ v ∈ S, absorbedSupply tail head I v : ℤ) ≤
      (∑ a ∈ outCut tail head S, X.aggregate a) -
        ∑ a ∈ inCut tail head S, X.aggregate a := by
  have hcross := X.aggregate_cut_eq_absorbed_residuals hm S
  rw [if_pos hs] at hcross
  have h0 :
      0 ≤ (1 - (if I.terminal 0 ∈ S then 1 else 0) : ℝ) := by
    split_ifs <;> norm_num
  have h1 :
      0 ≤ (1 - (if I.terminal 1 ∈ S then 1 else 0) : ℝ) := by
    split_ifs <;> norm_num
  nlinarith [
    mul_nonneg I.rho1_nonneg h0,
    mul_nonneg I.rho2_nonneg h1]

/-- Exact source-outside expansion for the absorbed supply when `m=1`. -/
theorem K3FractionalFlow.inCut_aggregate_eq_absorbed_source_out
    (X : K3FractionalFlow tail head I)
    (hm : I.m = 1)
    (S : Finset V)
    (hs : I.source ∉ S) :
    (∑ a ∈ inCut tail head S, X.aggregate a) =
      (∑ a ∈ outCut tail head S, X.aggregate a) -
        I.c * (∑ v ∈ S, absorbedSupply tail head I v : ℤ) +
        I.rho1 * (if I.terminal 0 ∈ S then 1 else 0) +
        I.rho2 * (if I.terminal 1 ∈ S then 1 else 0) := by
  have hcross := X.aggregate_cut_eq_absorbed_residuals hm S
  rw [if_neg hs] at hcross
  split_ifs at hcross ⊢ <;> linarith

/-- Ordinary lower supply is nonpositive on a set not containing the
source. -/
theorem lowerSupply_sum_nonpos_of_source_not_mem
    (S : Finset V) (hs : I.source ∉ S) :
    (∑ v ∈ S, lowerSupply tail head I v) ≤ 0 := by
  rw [lowerSupply_sum]
  simp [hs]
  have hq := I.one_le_q
  split_ifs <;> omega

/-- Absorbed supply is nonpositive on a set not containing the source. -/
theorem absorbedSupply_sum_nonpos_of_source_not_mem
    (S : Finset V) (hs : I.source ∉ S) :
    (∑ v ∈ S, absorbedSupply tail head I v) ≤ 0 := by
  rw [absorbedSupply_sum]
  simp [hs]
  have hq := I.one_le_q
  split_ifs <;> omega

/-- The complete extended Hoffman cut condition for FINAL-CAP in the
ordinary `m ≥ 2` carrier system. -/
theorem finalCap_cut_m_ge_two
    (X : K3FractionalFlow tail head I)
    (hdec : ∀ i,
      PathDecomposition tail head I.source (I.terminal i)
        (I.demand i) (X.commodity i))
    (hm : (2 : ℤ) ≤ I.m) :
    ExtendedHoffmanCutCondition tail head
      X.undiscountedLower (thinUpper X)
      (lowerSupply tail head I) := by
  classical
  intro S
  by_cases hinfinite :
      ∃ a ∈ outCut tail head S, ¬X.Thin a
  · left
    obtain ⟨a, ha, hnotThin⟩ := hinfinite
    exact ⟨a, ha, by simp [thinUpper, hnotThin]⟩
  · right
    have hthin :
        ∀ a ∈ outCut tail head S, X.Thin a := by
      intro a ha
      by_contra hnot
      exact hinfinite ⟨a, ha, hnot⟩
    rw [thinUpper_sum_eq_card X (outCut tail head S) hthin]
    by_cases hout : (outCut tail head S).Nonempty
    · let k : ℤ := ((outCut tail head S).card : ℤ)
      let B : ℤ := ∑ v ∈ S, lowerSupply tail head I v
      let L : ℤ :=
        ∑ a ∈ inCut tail head S, X.undiscountedLower a
      have hk : 0 ≤ k := by
        dsimp [k]
        omega
      have hkReal : 0 ≤ (k : ℝ) := by exact_mod_cast hk
      have hmass :
          (∑ a ∈ outCut tail head S, X.aggregate a) <
            (k : ℝ) * I.d3 := by
        simpa [k] using
          X.sum_aggregate_lt_card_mul_d3
            (outCut tail head S) hout hthin
      by_contra hcut
      have hviol : k + 1 ≤ B + L := by
        dsimp [k, B, L] at *
        omega
      have hviolReal :
          (k : ℝ) + 1 ≤ (B : ℝ) + (L : ℝ) := by
        exact_mod_cast hviol
      have hviolScaled :
          ((k : ℝ) + 1) * I.c ≤
            ((B : ℝ) + (L : ℝ)) * I.c :=
        mul_le_mul_of_nonneg_right hviolReal I.e2_pos.le
      have hInNonneg :
          0 ≤ ∑ a ∈ inCut tail head S, X.aggregate a :=
        Finset.sum_nonneg fun a _ => (X.isFractional tail head).1 a
      have hP1InNonneg :
          0 ≤ ∑ a ∈ inCut tail head S, X.normalized 0 a :=
        Finset.sum_nonneg fun a _ => X.normalized_nonneg 0 a
      have hc : 0 < I.c := I.e2_pos
      have hd3c : I.d3 ≤ I.c := by
        simpa [K3Instance.c, K3Instance.e3] using I.e3_le_e2
      have hkD3C :
          (k : ℝ) * I.d3 ≤ (k : ℝ) * I.c :=
        mul_le_mul_of_nonneg_left hd3c hkReal
      by_cases hs : I.source ∈ S
      · have hcarrier :=
          X.c_mul_lowerSupply_le_cut_of_source_mem S hs
        change
          I.c * (B : ℝ) ≤
            (∑ a ∈ outCut tail head S, X.aggregate a) -
              ∑ a ∈ inCut tail head S, X.aggregate a at hcarrier
        by_cases hsupport :
            ∃ a ∈ inCut tail head S,
              X.undiscountedLower a ≠ 0
        · have hlower :=
            X.c_mul_sum_undiscountedLower_lt_sharp
              hdec (inCut tail head S) hsupport
          change
            I.c * (L : ℝ) <
              (∑ a ∈ inCut tail head S, X.aggregate a) -
                I.rho1 *
                  ∑ a ∈ inCut tail head S, X.normalized 0 a at hlower
          have hrhoP1 :
              0 ≤ I.rho1 *
                ∑ a ∈ inCut tail head S, X.normalized 0 a :=
            mul_nonneg I.rho1_nonneg hP1InNonneg
          nlinarith
        · push Not at hsupport
          have hLzero : L = 0 := by
            dsimp [L]
            apply Finset.sum_eq_zero
            intro a ha
            exact hsupport a ha
          rw [hLzero] at hviolReal hviolScaled
          norm_num at hviolReal hviolScaled
          nlinarith
      · have hs' : I.source ∉ S := hs
        by_cases hsupport :
            ∃ a ∈ inCut tail head S,
              X.undiscountedLower a ≠ 0
        · have hlower :=
            X.c_mul_sum_undiscountedLower_lt_sharp
              hdec (inCut tail head S) hsupport
          change
            I.c * (L : ℝ) <
              (∑ a ∈ inCut tail head S, X.aggregate a) -
                I.rho1 *
                  ∑ a ∈ inCut tail head S, X.normalized 0 a at hlower
          have hcross :=
            X.inCut_aggregate_eq_lower_source_out S hs'
          change
            (∑ a ∈ inCut tail head S, X.aggregate a) =
              (∑ a ∈ outCut tail head S, X.aggregate a) -
                I.c * (B : ℝ) +
                I.rho1 *
                  (if I.terminal 0 ∈ S then 1 else 0) +
                I.rho2 *
                  (if I.terminal 1 ∈ S then 1 else 0) +
                I.d3 *
                  (if I.terminal 2 ∈ S then 1 else 0) at hcross
          have hp1 :=
            X.normalizedFirst_inCut_ge_indicator S hs'
          have hrhoCancel :
              I.rho1 *
                  (if I.terminal 0 ∈ S then (1 : ℝ) else 0) ≤
                I.rho1 *
                  ∑ a ∈ inCut tail head S, X.normalized 0 a :=
            mul_le_mul_of_nonneg_left hp1 I.rho1_nonneg
          have hi1 :
              0 ≤ (if I.terminal 1 ∈ S then (1 : ℝ) else 0) ∧
              (if I.terminal 1 ∈ S then (1 : ℝ) else 0) ≤ 1 := by
            split_ifs <;> norm_num
          have hi2 :
              0 ≤ (if I.terminal 2 ∈ S then (1 : ℝ) else 0) ∧
              (if I.terminal 2 ∈ S then (1 : ℝ) else 0) ≤ 1 := by
            split_ifs <;> norm_num
          have hresidual :
              I.rho2 *
                    (if I.terminal 1 ∈ S then (1 : ℝ) else 0) +
                  I.d3 *
                    (if I.terminal 2 ∈ S then (1 : ℝ) else 0) <
                2 * I.d3 := by
            have hrho := I.rho2_lt_e3
            change I.rho2 < I.d3 at hrho
            nlinarith [
              mul_le_mul_of_nonneg_left hi1.2 I.rho2_nonneg,
              mul_le_mul_of_nonneg_left hi2.2 I.d3_pos.le]
          have h2d3c : 2 * I.d3 ≤ I.c :=
            two_e3_le_c_of_two_le_m (I := I) hm
          have hkD3 :
              (k : ℝ) * I.d3 ≤ (k : ℝ) * I.c :=
            mul_le_mul_of_nonneg_left hd3c hkReal
          have hclosing :
              ((k : ℝ) + 2) * I.d3 ≤
                ((k : ℝ) + 1) * I.c := by
            nlinarith
          nlinarith
        · push Not at hsupport
          have hLzero : L = 0 := by
            dsimp [L]
            apply Finset.sum_eq_zero
            intro a ha
            exact hsupport a ha
          have hBnonpos :
              B ≤ 0 := by
            dsimp [B]
            exact lowerSupply_sum_nonpos_of_source_not_mem S hs'
          omega
    · have houtEmpty :
          outCut tail head S = ∅ :=
        Finset.not_nonempty_iff_eq_empty.mp hout
      have hclosed : SuccessorClosed tail head S := houtEmpty
      have hbase :=
        undiscountedLower_successorClosed_cut X hdec hm S hclosed
      simpa [houtEmpty] using hbase

/-- The complete extended Hoffman cut condition for FINAL-CAP in the
absorbed `m=1` carrier system. -/
theorem finalCap_cut_m_eq_one
    (X : K3FractionalFlow tail head I)
    (hdec : ∀ i,
      PathDecomposition tail head I.source (I.terminal i)
        (I.demand i) (X.commodity i))
    (hm : I.m = 1) :
    ExtendedHoffmanCutCondition tail head
      X.undiscountedLower (thinUpper X)
      (absorbedSupply tail head I) := by
  classical
  intro S
  by_cases hinfinite :
      ∃ a ∈ outCut tail head S, ¬X.Thin a
  · left
    obtain ⟨a, ha, hnotThin⟩ := hinfinite
    exact ⟨a, ha, by simp [thinUpper, hnotThin]⟩
  · right
    have hthin :
        ∀ a ∈ outCut tail head S, X.Thin a := by
      intro a ha
      by_contra hnot
      exact hinfinite ⟨a, ha, hnot⟩
    rw [thinUpper_sum_eq_card X (outCut tail head S) hthin]
    by_cases hout : (outCut tail head S).Nonempty
    · let k : ℤ := ((outCut tail head S).card : ℤ)
      let B : ℤ := ∑ v ∈ S, absorbedSupply tail head I v
      let L : ℤ :=
        ∑ a ∈ inCut tail head S, X.undiscountedLower a
      have hk : 0 ≤ k := by
        dsimp [k]
        omega
      have hkReal : 0 ≤ (k : ℝ) := by exact_mod_cast hk
      have hmass :
          (∑ a ∈ outCut tail head S, X.aggregate a) <
            (k : ℝ) * I.d3 := by
        simpa [k] using
          X.sum_aggregate_lt_card_mul_d3
            (outCut tail head S) hout hthin
      have hc : 0 < I.c := I.e2_pos
      have hcEq : I.c = I.d3 := by
        unfold K3Instance.c K3Instance.e2 K3Instance.d3
        rw [hm]
        norm_num
      by_contra hcut
      have hviol : k + 1 ≤ B + L := by
        dsimp [k, B, L] at *
        omega
      have hviolReal :
          (k : ℝ) + 1 ≤ (B : ℝ) + (L : ℝ) := by
        exact_mod_cast hviol
      have hviolScaled :
          ((k : ℝ) + 1) * I.c ≤
            ((B : ℝ) + (L : ℝ)) * I.c :=
        mul_le_mul_of_nonneg_right hviolReal hc.le
      have hInNonneg :
          0 ≤ ∑ a ∈ inCut tail head S, X.aggregate a :=
        Finset.sum_nonneg fun a _ => (X.isFractional tail head).1 a
      have hP1InNonneg :
          0 ≤ ∑ a ∈ inCut tail head S, X.normalized 0 a :=
        Finset.sum_nonneg fun a _ => X.normalized_nonneg 0 a
      by_cases hs : I.source ∈ S
      · have hcarrier :=
          X.c_mul_absorbedSupply_le_cut_of_source_mem hm S hs
        change
          I.c * (B : ℝ) ≤
            (∑ a ∈ outCut tail head S, X.aggregate a) -
              ∑ a ∈ inCut tail head S, X.aggregate a at hcarrier
        by_cases hsupport :
            ∃ a ∈ inCut tail head S,
              X.undiscountedLower a ≠ 0
        · have hlower :=
            X.c_mul_sum_undiscountedLower_lt_sharp
              hdec (inCut tail head S) hsupport
          change
            I.c * (L : ℝ) <
              (∑ a ∈ inCut tail head S, X.aggregate a) -
                I.rho1 *
                  ∑ a ∈ inCut tail head S, X.normalized 0 a at hlower
          have hrhoP1 :
              0 ≤ I.rho1 *
                ∑ a ∈ inCut tail head S, X.normalized 0 a :=
            mul_nonneg I.rho1_nonneg hP1InNonneg
          nlinarith
        · push Not at hsupport
          have hLzero : L = 0 := by
            dsimp [L]
            apply Finset.sum_eq_zero
            intro a ha
            exact hsupport a ha
          rw [hLzero] at hviolReal hviolScaled
          norm_num at hviolReal hviolScaled
          nlinarith
      · have hs' : I.source ∉ S := hs
        by_cases hsupport :
            ∃ a ∈ inCut tail head S,
              X.undiscountedLower a ≠ 0
        · have hlower :=
            X.c_mul_sum_undiscountedLower_lt_sharp
              hdec (inCut tail head S) hsupport
          change
            I.c * (L : ℝ) <
              (∑ a ∈ inCut tail head S, X.aggregate a) -
                I.rho1 *
                  ∑ a ∈ inCut tail head S, X.normalized 0 a at hlower
          have hcross :=
            X.inCut_aggregate_eq_absorbed_source_out hm S hs'
          change
            (∑ a ∈ inCut tail head S, X.aggregate a) =
              (∑ a ∈ outCut tail head S, X.aggregate a) -
                I.c * (B : ℝ) +
                I.rho1 *
                  (if I.terminal 0 ∈ S then 1 else 0) +
                I.rho2 *
                  (if I.terminal 1 ∈ S then 1 else 0) at hcross
          have hp1 :=
            X.normalizedFirst_inCut_ge_indicator S hs'
          have hrhoCancel :
              I.rho1 *
                  (if I.terminal 0 ∈ S then (1 : ℝ) else 0) ≤
                I.rho1 *
                  ∑ a ∈ inCut tail head S, X.normalized 0 a :=
            mul_le_mul_of_nonneg_left hp1 I.rho1_nonneg
          have hi1 :
              0 ≤ (if I.terminal 1 ∈ S then (1 : ℝ) else 0) ∧
              (if I.terminal 1 ∈ S then (1 : ℝ) else 0) ≤ 1 := by
            split_ifs <;> norm_num
          have hresidual :
              I.rho2 *
                  (if I.terminal 1 ∈ S then (1 : ℝ) else 0) <
                I.c := by
            have hrho := I.rho2_lt_e3
            change I.rho2 < I.d3 at hrho
            nlinarith [
              mul_le_mul_of_nonneg_left hi1.2 I.rho2_nonneg]
          nlinarith
        · push Not at hsupport
          have hLzero : L = 0 := by
            dsimp [L]
            apply Finset.sum_eq_zero
            intro a ha
            exact hsupport a ha
          have hBnonpos :
              B ≤ 0 := by
            dsimp [B]
            exact absorbedSupply_sum_nonpos_of_source_not_mem S hs'
          omega
    · have houtEmpty :
          outCut tail head S = ∅ :=
        Finset.not_nonempty_iff_eq_empty.mp hout
      have hclosed : SuccessorClosed tail head S := houtEmpty
      have hbase :=
        absorbedLower_successorClosed_cut X hdec hm S hclosed
      simpa [houtEmpty] using hbase

/-- A nonnegative integral carrier above the hard lower windows and capped
by one on every thin arc. -/
structure ThinCappedCarrier
    (X : K3FractionalFlow tail head I)
    (supply : V → ℤ) where
  carrier : A → ℤ
  nonneg : ∀ a, 0 ≤ carrier a
  lower : ∀ a, X.undiscountedLower a ≤ carrier a
  thin_cap : ∀ a, X.Thin a → carrier a ≤ 1
  divergence : ∀ v, div tail head carrier v = supply v

/-- **K20 / FINAL-CAP, `m ≥ 2`.**  There is an ordinary thin-capped
carrier.  The proof actually does not need the open-regime inequality
`0 < ρ₂`; hence this declaration is explicitly slightly stronger than the
paper statement, rather than silently changing its scope. -/
theorem finalCap_m_ge_two
    (X : K3FractionalFlow tail head I)
    (hdec : ∀ i,
      PathDecomposition tail head I.source (I.terminal i)
        (I.demand i) (X.commodity i))
    (hm : (2 : ℤ) ≤ I.m) :
    Nonempty
      (ThinCappedCarrier X (lowerSupply tail head I)) := by
  classical
  obtain ⟨n, hn⟩ :=
    extendedBoundedTransshipment_of_cut tail head
      (thinUpper_boundsValid X hdec)
      (lowerSupply_sum_zero
        (tail := tail) (head := head) (I := I))
      (finalCap_cut_m_ge_two X hdec hm)
  refine ⟨{
    carrier := n
    nonneg := ?_
    lower := fun a => (hn.1 a).1
    thin_cap := ?_
    divergence := hn.2 }⟩
  · intro a
    exact (X.undiscountedLower_nonneg a).trans (hn.1 a).1
  · intro a hthin
    exact (hn.1 a).2 1 (by simp [thinUpper, hthin])

/-- **K20 / FINAL-CAP, `m=1`.**  There is an absorbed thin-capped
carrier.  As above, the proof remains valid without assuming `0 < ρ₂`. -/
theorem finalCap_m_eq_one
    (X : K3FractionalFlow tail head I)
    (hdec : ∀ i,
      PathDecomposition tail head I.source (I.terminal i)
        (I.demand i) (X.commodity i))
    (hm : I.m = 1) :
    Nonempty
      (ThinCappedCarrier X (absorbedSupply tail head I)) := by
  classical
  obtain ⟨n, hn⟩ :=
    extendedBoundedTransshipment_of_cut tail head
      (thinUpper_boundsValid X hdec)
      (absorbedSupply_sum_zero
        (tail := tail) (head := head) (I := I))
      (finalCap_cut_m_eq_one X hdec hm)
  refine ⟨{
    carrier := n
    nonneg := ?_
    lower := fun a => (hn.1 a).1
    thin_cap := ?_
    divergence := hn.2 }⟩
  · intro a
    exact (X.undiscountedLower_nonneg a).trans (hn.1 a).1
  · intro a hthin
    exact (hn.1 a).2 1 (by simp [thinUpper, hthin])

end Msverify

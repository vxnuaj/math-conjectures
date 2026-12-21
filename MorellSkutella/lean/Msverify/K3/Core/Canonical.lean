/- Canonical T3 coordinates and strict load-triggered rows, also at zero remainder. -/
import Msverify.K3.Core.T3Reduction
import Msverify.Foundations.Certificates

namespace Msverify

variable {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
variable {tail head : A → V} {I : K3Instance tail head}
variable (X : K3FractionalFlow tail head I)

structure StrictSharing : Prop where
  first_second : ∀ a, X.aggregate a < I.d2 → X.normalized 0 a + X.normalized 1 a < 1
  first_third : ∀ a, X.aggregate a < I.d3 → X.normalized 0 a + X.normalized 2 a < 1
  second_third : ∀ a, X.aggregate a < I.d2 + I.d3 - I.d1 →
    X.normalized 1 a + X.normalized 2 a < 1
  triple : ∀ a, X.aggregate a < I.d2 + I.d3 →
    X.normalized 0 a + X.normalized 1 a + X.normalized 2 a < 2

theorem strictSharing : StrictSharing X := by
  have h3 (a : A) :
      I.d3 * (X.normalized 0 a + X.normalized 1 a + X.normalized 2 a) ≤ X.aggregate a := by
    rw [X.aggregate_eq_normalized_three]
    nlinarith [mul_le_mul_of_nonneg_right (I.d3_le_d2.trans I.d2_le_d1) (X.normalized_nonneg 0 a),
      mul_le_mul_of_nonneg_right I.d3_le_d2 (X.normalized_nonneg 1 a)]
  have ht (a : A) (h : X.aggregate a < I.d3) :
      X.normalized 0 a + X.normalized 1 a + X.normalized 2 a < 1 := by
    apply lt_of_mul_lt_mul_left _ I.d3_pos.le
    simpa using (h3 a).trans_lt h
  constructor
  · intro a h
    apply lt_of_mul_lt_mul_left _ I.d2_pos.le
    rw [mul_one]
    apply lt_of_le_of_lt _ h
    rw [X.aggregate_eq_normalized_three]
    nlinarith [mul_le_mul_of_nonneg_right I.d2_le_d1 (X.normalized_nonneg 0 a),
      mul_nonneg I.d3_pos.le (X.normalized_nonneg 2 a)]
  · intro a h
    linarith [ht a h,X.normalized_nonneg 1 a]
  · intro a h
    have hl : X.aggregate a < I.d3 := by linarith [I.d2_le_d1]
    linarith [ht a hl,X.normalized_nonneg 0 a]
  · intro a h
    by_contra! hu
    rw [X.aggregate_eq_normalized_three] at h
    exact h.not_ge (ordered_three_weight_minimum I.d3_pos.le I.d3_le_d2 I.d2_le_d1
      (X.normalized_nonneg 0 a) (X.normalized_nonneg 1 a) (X.normalized_nonneg 2 a)
      (X.windows.normalized_bounds 2 a).2 hu)

/-- The coordinates are part of the statement, and no open-regime
or decomposition hypothesis is needed. -/
theorem canonical_fractional :
    ∃ S : T3FractionalSolution X,
      S.carrier = fractionalT3Carrier X ∧ S.first = X.normalized 0 ∧
      S.second = X.normalized 1 ∧ S.third = X.normalized 2 ∧
      (∀ a, X.roundedAggregate a + X.lowerWindow a - I.c <
        I.c * S.carrier a + I.e3 * S.third a) ∧ StrictSharing X := by
  have hw (a : A) : X.roundedAggregate a + X.lowerWindow a - I.c <
      I.c * fractionalT3Carrier X a + I.e3 * X.normalized 2 a := by
    rw [fractionalT3Carrier_rounded_identity]
    have he : I.rho2 < I.c := I.rho2_lt_e3.trans_le I.e3_le_e2
    linarith [(X.windows.lower_bounds a).2.2]
  have hq : (1 : ℝ) ≤ I.q := by exact_mod_cast I.one_le_q
  have hs := strictSharing X
  refine ⟨⟨fractionalT3Carrier X,X.normalized 0,X.normalized 1,X.normalized 2,
    fractionalT3Carrier_nonneg X,fractionalT3Carrier_div X,
    ⟨X.normalized_nonneg 0,X.div_normalized 0⟩,
    ⟨X.normalized_nonneg 1,X.div_normalized 1⟩,
    ⟨X.normalized_nonneg 2,X.div_normalized 2⟩,fun a => (hw a).le,?_,?_,
    fun a h => (hs.first_second a h).le,fun a h => (hs.first_third a h).le,
    fun a h => (hs.second_third a h).le,fun a h => (hs.triple a h).le⟩,
    rfl,rfl,rfl,rfl,hw,hs⟩
  · intro a
    unfold fractionalT3Carrier
    nlinarith [mul_le_mul_of_nonneg_right hq (X.normalized_nonneg 0 a)]
  · intro a
    unfold fractionalT3Carrier
    nlinarith [mul_nonneg (sub_nonneg.mpr hq)
      (sub_nonneg.mpr (X.windows.normalized_bounds 0 a).2)]

end Msverify

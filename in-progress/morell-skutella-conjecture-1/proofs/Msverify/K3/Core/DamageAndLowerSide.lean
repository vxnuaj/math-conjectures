/-
# DamageAndLowerSide.lean — Stage 3 / K08--K11

Exact graph-level damage predicates, the repaired lower-side theorem, and
the raw sufficiency theorem.  The lower-side proof consumes the full UN(3)
theorem from `UnitsOfNFull.lean`; it does not assume the formerly missing
slot bound.
-/
import Msverify.K3.Core.UnitsOfNFull

namespace Msverify

variable {V A : Type*} [Fintype V] [Fintype A]
variable [DecidableEq V] [DecidableEq A]
variable {tail head : A → V}
variable {I : K3Instance tail head}

/-- Load of three explicitly labelled selected paths. -/
def threePathLoad
    (I : K3Instance tail head)
    (Q : DirectedPath tail head I.source (I.terminal 0))
    (R : DirectedPath tail head I.source (I.terminal 1))
    (P : DirectedPath tail head I.source (I.terminal 2))
    (a : A) : ℝ :=
  I.d1 * (Q.flow a : ℝ) +
    I.d2 * (R.flow a : ℝ) +
    I.d3 * (P.flow a : ℝ)

/-- Lower-side safety at every arc. -/
def LowerSafe
    (X : K3FractionalFlow tail head I)
    (Q : DirectedPath tail head I.source (I.terminal 0))
    (R : DirectedPath tail head I.source (I.terminal 1))
    (P : DirectedPath tail head I.source (I.terminal 2)) : Prop :=
  ∀ a, X.aggregate a - threePathLoad I Q R P a ≤ I.d1

/-- Upper-side safety at every arc. -/
def UpperSafe
    (X : K3FractionalFlow tail head I)
    (Q : DirectedPath tail head I.source (I.terminal 0))
    (R : DirectedPath tail head I.source (I.terminal 1))
    (P : DirectedPath tail head I.source (I.terminal 2)) : Prop :=
  ∀ a, threePathLoad I Q R P a - X.aggregate a ≤ I.d1

/-- Exact four nontrivial upper-damage thresholds (K08/DA). -/
def DamageThresholds
    (X : K3FractionalFlow tail head I)
    (Q : DirectedPath tail head I.source (I.terminal 0))
    (R : DirectedPath tail head I.source (I.terminal 1))
    (P : DirectedPath tail head I.source (I.terminal 2)) : Prop :=
  ∀ a,
    (Q.flow a = 1 → R.flow a = 1 → P.flow a = 0 →
      I.d2 ≤ X.aggregate a) ∧
    (Q.flow a = 1 → R.flow a = 0 → P.flow a = 1 →
      I.d3 ≤ X.aggregate a) ∧
    (Q.flow a = 0 → R.flow a = 1 → P.flow a = 1 →
      I.d2 + I.d3 - I.d1 ≤ X.aggregate a) ∧
    (Q.flow a = 1 → R.flow a = 1 → P.flow a = 1 →
      I.d2 + I.d3 ≤ X.aggregate a)

/-- K08/DA's exact algebraic equivalence on one arc. -/
theorem upper_damage_iff_threshold
    (X : K3FractionalFlow tail head I)
    (Q : DirectedPath tail head I.source (I.terminal 0))
    (R : DirectedPath tail head I.source (I.terminal 1))
    (P : DirectedPath tail head I.source (I.terminal 2))
    (a : A) :
    threePathLoad I Q R P a - X.aggregate a ≤ I.d1 ↔
      threePathLoad I Q R P a - I.d1 ≤ X.aggregate a := by
  constructor <;> intro h <;> linarith

/-- **K08 / DA.**  The four displayed thresholds are jointly equivalent to
upper-side safety; the remaining four sharing patterns are automatic. -/
theorem damageThresholds_iff_upperSafe
    (X : K3FractionalFlow tail head I)
    (Q : DirectedPath tail head I.source (I.terminal 0))
    (R : DirectedPath tail head I.source (I.terminal 1))
    (P : DirectedPath tail head I.source (I.terminal 2)) :
    DamageThresholds X Q R P ↔ UpperSafe X Q R P := by
  constructor
  · intro hthreshold a
    have hQ := Q.flow_eq_zero_or_one a
    have hR := R.flow_eq_zero_or_one a
    have hP := P.flow_eq_zero_or_one a
    have hx : 0 ≤ X.aggregate a := by
      unfold K3FractionalFlow.aggregate
      exact Finset.sum_nonneg fun i _ => X.nonneg i a
    rcases hQ with hQ | hQ <;>
      rcases hR with hR | hR <;>
      rcases hP with hP | hP
    · simp only [threePathLoad]
      rw [hQ, hR, hP]
      norm_num
      linarith [I.d1_pos]
    · simp only [threePathLoad]
      rw [hQ, hR, hP]
      norm_num
      linarith [I.d3_le_d2, I.d2_le_d1]
    · simp only [threePathLoad]
      rw [hQ, hR, hP]
      norm_num
      linarith [I.d2_le_d1]
    · simp only [threePathLoad]
      rw [hQ, hR, hP]
      norm_num
      have ht := (hthreshold a).2.2.1 hQ hR hP
      linarith
    · simp only [threePathLoad]
      rw [hQ, hR, hP]
      norm_num
      exact hx
    · simp only [threePathLoad]
      rw [hQ, hR, hP]
      norm_num
      have ht := (hthreshold a).2.1 hQ hR hP
      linarith
    · simp only [threePathLoad]
      rw [hQ, hR, hP]
      norm_num
      have ht := (hthreshold a).1 hQ hR hP
      linarith
    · simp only [threePathLoad]
      rw [hQ, hR, hP]
      norm_num
      have ht := (hthreshold a).2.2.2 hQ hR hP
      linarith
  · intro hupper a
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hQ hR hP
      have h := hupper a
      simp [UpperSafe, threePathLoad, hQ, hR, hP] at h
      linarith
    · intro hQ hR hP
      have h := hupper a
      simp [UpperSafe, threePathLoad, hQ, hR, hP] at h
      linarith
    · intro hQ hR hP
      have h := hupper a
      simp [UpperSafe, threePathLoad, hQ, hR, hP] at h
      linarith
    · intro hQ hR hP
      have h := hupper a
      simp [UpperSafe, threePathLoad, hQ, hR, hP] at h
      linarith

/-- The algebraic lower estimate at the heart of the repaired lower-side
theorem. -/
theorem lowerSide_base_estimate
    (X : K3FractionalFlow tail head I)
    (hdec : ∀ i,
      PathDecomposition tail head I.source (I.terminal i)
        (I.demand i) (X.commodity i))
    (n : A → ℤ)
    (Q : DirectedPath tail head I.source (I.terminal 0))
    (R : DirectedPath tail head I.source (I.terminal 1))
    (P : DirectedPath tail head I.source (I.terminal 2))
    (hhard : ∀ a,
      X.roundedAggregate a + X.lowerWindow a - I.c ≤
        I.c * (n a : ℝ) + I.e3 * (P.flow a : ℝ))
    (a : A) :
    I.e1 * (Q.flow a : ℝ) +
        I.c * (R.flow a : ℝ) -
        I.c - I.c * (n a : ℝ) +
        I.rho1 * (Q.flow a : ℝ) +
        I.rho2 * (R.flow a : ℝ) - I.rho1 ≤
      threePathLoad I Q R P a - X.aggregate a := by
  have hwindow := k3_window_certificate X hdec
  have hloadDiff := hwindow.load_difference a
  have hlower :
      I.rho2 * X.normalized 1 a -
          I.rho1 * (1 - X.normalized 0 a) ≤
        X.lowerWindow a := by
    unfold K3FractionalFlow.lowerWindow
    exact le_max_left _ _
  have hd1 : I.d1 = I.e1 + I.rho1 := by
    unfold K3Instance.rho1
    ring
  have hc_d1 : I.c ≤ I.d1 := by
    exact I.e2_le_d2.trans I.d2_le_d1
  have hd2 : I.d2 = I.c + I.rho2 := by
    unfold K3Instance.rho2 K3Instance.c
    ring
  have hd3 : I.d3 = I.e3 := rfl
  unfold threePathLoad
  rw [hd1, hd2, hd3]
  nlinarith [hhard a]

/-- **K09 / LS (repaired exact form).**  Hard lower windows and domination
alone imply lower-side safety because full UN(3) supplies both missing slot
properties. -/
theorem lowerSide_theorem
    (X : K3FractionalFlow tail head I)
    (hdec : ∀ i,
      PathDecomposition tail head I.source (I.terminal i)
        (I.demand i) (X.commodity i))
    (n : A → ℤ)
    (hnonneg : ∀ a, 0 ≤ n a)
    (hdiv : ∀ v,
      div tail head n v = lowerSupply tail head I v)
    (Q : DirectedPath tail head I.source (I.terminal 0))
    (R : DirectedPath tail head I.source (I.terminal 1))
    (P : DirectedPath tail head I.source (I.terminal 2))
    (hdom : ∀ a, Q.flow a + R.flow a ≤ n a)
    (hhard : ∀ a,
      X.roundedAggregate a + X.lowerWindow a - I.c ≤
        I.c * (n a : ℝ) + I.e3 * (P.flow a : ℝ)) :
    LowerSafe X Q R P := by
  intro a
  have hbase :=
    lowerSide_base_estimate X hdec n Q R P hhard a
  have hslot :=
    unitsOfN_slot_cap n hnonneg hdiv Q R hdom a
  have hforced :=
    unitsOfN_forced_first n hnonneg hdiv Q R hdom a
  have hQ := Q.flow_eq_zero_or_one a
  have hR := R.flow_eq_zero_or_one a
  have hq : (1 : ℤ) ≤ I.q := I.one_le_q
  have hc : 0 < I.c := I.e2_pos
  have hrho1 : 0 ≤ I.rho1 := I.rho1_nonneg
  have hrho2 : 0 ≤ I.rho2 := I.rho2_nonneg
  have he1 : I.e1 = (I.q : ℝ) * I.c := rfl
  have hd1 : I.d1 = I.e1 + I.rho1 := by
    unfold K3Instance.rho1
    ring
  have hc_d1 : I.c ≤ I.d1 :=
    I.e2_le_d2.trans I.d2_le_d1
  have hc_bound : I.c ≤ (I.q : ℝ) * I.c + I.rho1 := by
    rw [← he1, ← hd1]
    exact hc_d1
  rcases hQ with hQ | hQ <;> rcases hR with hR | hR
  · have hn : n a ≤ I.q - 1 := by
      by_contra hnot
      have hge : I.q ≤ n a := by omega
      have heq : n a = I.q := by omega
      have hfull : n a - R.flow a = I.q := by omega
      have := hforced hfull
      omega
    rw [hQ, hR] at hbase
    norm_num at hbase
    rw [hd1, he1]
    have hnreal : (n a : ℝ) ≤ (I.q : ℝ) - 1 := by
      exact_mod_cast hn
    nlinarith
  · have hn : n a ≤ I.q := by
      by_contra hnot
      have heq : n a = I.q + 1 := by omega
      have hfull : n a - R.flow a = I.q := by omega
      have := hforced hfull
      omega
    rw [hQ, hR] at hbase
    norm_num at hbase
    rw [hd1, he1]
    have hnreal : (n a : ℝ) ≤ (I.q : ℝ) := by
      exact_mod_cast hn
    have hmul :
        I.c * (n a : ℝ) ≤ I.c * (I.q : ℝ) :=
      mul_le_mul_of_nonneg_left hnreal hc.le
    nlinarith
  · have hn : n a ≤ I.q := by
      simpa [hR] using hslot
    rw [hQ, hR] at hbase
    norm_num at hbase
    rw [hd1, he1]
    have hnreal : (n a : ℝ) ≤ (I.q : ℝ) := by
      exact_mod_cast hn
    have hmul :
        I.c * (n a : ℝ) ≤ I.c * (I.q : ℝ) :=
      mul_le_mul_of_nonneg_left hnreal hc.le
    nlinarith
  · have hn : n a ≤ I.q + 1 := by
      simpa [hR] using hslot
    rw [hQ, hR] at hbase
    norm_num at hbase
    rw [hd1, he1]
    have hnreal : (n a : ℝ) ≤ (I.q : ℝ) + 1 := by
      exact_mod_cast hn
    have hmul :
        I.c * (n a : ℝ) ≤ I.c * ((I.q : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left hnreal hc.le
    nlinarith

/-- **K10 / SUF.**  The lower theorem plus the exact DA thresholds gives
both sides of the desired additive interval. -/
theorem raw_sufficiency
    (X : K3FractionalFlow tail head I)
    (Q : DirectedPath tail head I.source (I.terminal 0))
    (R : DirectedPath tail head I.source (I.terminal 1))
    (P : DirectedPath tail head I.source (I.terminal 2))
    (hlower : LowerSafe X Q R P)
    (hthreshold : DamageThresholds X Q R P) :
    ∀ a,
      |threePathLoad I Q R P a - X.aggregate a| ≤ I.d1 := by
  have hupper :=
    (damageThresholds_iff_upperSafe X Q R P).mp hthreshold
  intro a
  rw [abs_le]
  constructor
  · have h := hlower a
    linarith
  · exact hupper a

/-- **K11 / CI (consistency identities).**  At an arc satisfying the
upper carrier window, every pair threshold and the triple threshold follow
from domination. -/
theorem upperWindow_consistency
    (X : K3FractionalFlow tail head I)
    (hdec : ∀ i,
      PathDecomposition tail head I.source (I.terminal i)
        (I.demand i) (X.commodity i))
    (n : A → ℤ)
    (Q : DirectedPath tail head I.source (I.terminal 0))
    (R : DirectedPath tail head I.source (I.terminal 1))
    (P : DirectedPath tail head I.source (I.terminal 2))
    (hdom : ∀ a, Q.flow a + R.flow a ≤ n a)
    (a : A)
    (hupper :
      I.c * (n a : ℝ) + I.e3 * (P.flow a : ℝ) -
          X.roundedAggregate a ≤
        I.c - X.upperWindow a) :
    (Q.flow a = 1 → R.flow a = 1 → I.d2 ≤ X.aggregate a) ∧
    (Q.flow a = 1 → P.flow a = 1 → I.d3 ≤ X.aggregate a) ∧
    (R.flow a = 1 → P.flow a = 1 →
      I.d2 + I.d3 - I.d1 ≤ X.aggregate a) ∧
    (Q.flow a = 1 → R.flow a = 1 → P.flow a = 1 →
      I.d2 + I.d3 ≤ X.aggregate a) := by
  have hwindow := k3_window_certificate X hdec
  have hdiff := hwindow.load_difference a
  have hcomp := hwindow.upper_compensation a
  have hc : 0 < I.c := I.e2_pos
  have he3 : 0 < I.e3 := I.d3_pos
  have hd2 : I.d2 = I.c + I.rho2 := by
    unfold K3Instance.rho2 K3Instance.c
    ring
  have hd3 : I.d3 = I.e3 := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hQ hR
    have hn : (2 : ℤ) ≤ n a := by
      have := hdom a
      omega
    have hnreal : (2 : ℝ) ≤ (n a : ℝ) := by exact_mod_cast hn
    have hpnonneg : (0 : ℝ) ≤ (P.flow a : ℝ) := by
      exact_mod_cast P.flow_nonneg a
    have hcarrier :
        2 * I.c ≤ I.c * (n a : ℝ) := by
      nlinarith [mul_le_mul_of_nonneg_left hnreal hc.le]
    have hthird :
        0 ≤ I.e3 * (P.flow a : ℝ) :=
      mul_nonneg he3.le hpnonneg
    have hrounded :
        I.c + X.upperWindow a ≤ X.roundedAggregate a := by
      linarith
    have haggregate :
        I.c + I.rho2 ≤ X.aggregate a := by
      linarith
    rw [hd2]
    exact haggregate
  · intro hQ hP
    have hn : (1 : ℤ) ≤ n a := by
      have hRnonneg := R.flow_nonneg a
      have := hdom a
      omega
    have hnreal : (1 : ℝ) ≤ (n a : ℝ) := by exact_mod_cast hn
    have hPcast : (P.flow a : ℝ) = 1 := by exact_mod_cast hP
    have hcarrier :
        I.c ≤ I.c * (n a : ℝ) := by
      nlinarith [mul_le_mul_of_nonneg_left hnreal hc.le]
    have hrounded :
        I.e3 + X.upperWindow a ≤ X.roundedAggregate a := by
      rw [hPcast] at hupper
      norm_num at hupper
      linarith
    have haggregate :
        I.e3 + I.rho2 ≤ X.aggregate a := by
      linarith
    rw [hd3]
    exact (le_add_of_nonneg_right I.rho2_nonneg).trans haggregate
  · intro hR hP
    have hn : (1 : ℤ) ≤ n a := by
      have hQnonneg := Q.flow_nonneg a
      have := hdom a
      omega
    have hnreal : (1 : ℝ) ≤ (n a : ℝ) := by exact_mod_cast hn
    have hPcast : (P.flow a : ℝ) = 1 := by exact_mod_cast hP
    have hcarrier :
        I.c ≤ I.c * (n a : ℝ) := by
      nlinarith [mul_le_mul_of_nonneg_left hnreal hc.le]
    have hrounded :
        I.e3 + X.upperWindow a ≤ X.roundedAggregate a := by
      rw [hPcast] at hupper
      norm_num at hupper
      linarith
    have haggregate :
        I.e3 + I.rho2 ≤ X.aggregate a := by
      linarith
    have hd3le : I.d3 ≤ X.aggregate a := by
      rw [hd3]
      exact (le_add_of_nonneg_right I.rho2_nonneg).trans haggregate
    have hthreshold_le : I.d2 + I.d3 - I.d1 ≤ I.d3 := by
      linarith [I.d2_le_d1]
    exact hthreshold_le.trans hd3le
  · intro hQ hR hP
    have hn : (2 : ℤ) ≤ n a := by
      have := hdom a
      omega
    have hnreal : (2 : ℝ) ≤ (n a : ℝ) := by exact_mod_cast hn
    have hPcast : (P.flow a : ℝ) = 1 := by exact_mod_cast hP
    have hcarrier :
        2 * I.c ≤ I.c * (n a : ℝ) := by
      nlinarith [mul_le_mul_of_nonneg_left hnreal hc.le]
    have hrounded :
        I.c + I.e3 + X.upperWindow a ≤ X.roundedAggregate a := by
      rw [hPcast] at hupper
      norm_num at hupper
      linarith
    have haggregate :
        I.c + I.e3 + I.rho2 ≤ X.aggregate a := by
      linarith
    rw [hd2, hd3]
    linarith

end Msverify

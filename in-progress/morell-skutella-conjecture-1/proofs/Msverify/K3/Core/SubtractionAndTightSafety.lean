/-
# SubtractionAndTightSafety.lean — Stage 3 / K18--K19

The subtraction theorem is connected to the exact graph windows and their
integer ceiling counts.  Tight-entry safety is then proved separately for:

* the ordinary discounted carrier in the `m ≥ 2` regime; and
* the absorbed carrier in the `m = 1` regime.

Keeping the two systems separate prevents the historical ambiguity in
SUB-T about which carrier and which lower count are tight.
-/
import Msverify.K3.Core.T3Reduction
import Msverify.K3.Core.UnitsOfNFull

namespace Msverify

variable {V A : Type*} [Fintype V] [Fintype A]
variable [DecidableEq V] [DecidableEq A]
variable {tail head : A → V}
variable {I : K3Instance tail head}

/-- Integer ceiling support: a positive integer lower-count of at least `k`
forces the unrounded numerator above `k c`. -/
theorem ceilLower_ge_implies_strict
    {z c : ℝ} {k : ℤ}
    (hc : 0 < c) (hk : 1 ≤ k)
    (hcount :
      k ≤ ⌈max 0 (z - c) / c⌉) :
    (k : ℝ) * c < z := by
  let w := max 0 (z - c) / c
  have hceil : (⌈w⌉ : ℝ) < w + 1 :=
    Int.ceil_lt_add_one w
  have hkcast : (k : ℝ) ≤ (⌈w⌉ : ℝ) := by
    exact_mod_cast hcount
  have hkw : (k : ℝ) < w + 1 :=
    lt_of_le_of_lt hkcast hceil
  by_cases hz : z - c ≤ 0
  · have hmax : max 0 (z - c) = 0 := max_eq_left hz
    simp [w, hmax] at hkw
    have hkreal : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  · have hzpos : 0 < z - c := lt_of_not_ge hz
    have hlt :
        (k : ℝ) - 1 < (z - c) / c := by
      simpa [w, max_eq_right hzpos.le] using
        (show (k : ℝ) - 1 < w from by linarith)
    have hmul := (lt_div_iff₀ hc).mp hlt
    nlinarith

/-- **K18 / SUB, graph-level core.** -/
theorem subtraction_core
    (X : K3FractionalFlow tail head I)
    (hdec : ∀ i,
      PathDecomposition tail head I.source (I.terminal i)
        (I.demand i) (X.commodity i))
    (a : A) (k : ℤ)
    (hstrict :
      (k : ℝ) * I.c <
        X.roundedAggregate a + X.lowerWindow a) :
    (k : ℝ) * I.c < X.aggregate a := by
  exact hstrict.trans_le
    ((k3_window_certificate X hdec).lower_absorption a)

/-- K18's undiscounted/absorbed-count implication. -/
theorem subtraction_of_undiscountedLower
    (X : K3FractionalFlow tail head I)
    (hdec : ∀ i,
      PathDecomposition tail head I.source (I.terminal i)
        (I.demand i) (X.commodity i))
    (a : A) (k : ℤ) (hk : 1 ≤ k)
    (hcount : k ≤ X.undiscountedLower a) :
    (k : ℝ) * I.c < X.aggregate a := by
  have hstrict :=
    ceilLower_ge_implies_strict I.e2_pos hk hcount
  exact subtraction_core X hdec a k hstrict

/-- K18's discounted-count implication. -/
theorem subtraction_of_discountedLower
    (X : K3FractionalFlow tail head I)
    (hdec : ∀ i,
      PathDecomposition tail head I.source (I.terminal i)
        (I.demand i) (X.commodity i))
    (P : DirectedPath tail head I.source (I.terminal 2))
    (a : A) (k : ℤ) (hk : 1 ≤ k)
    (hcount : k ≤ X.discountedLower P a) :
    (k : ℝ) * I.c < X.aggregate a := by
  have hdiscounted :=
    ceilLower_ge_implies_strict I.e2_pos hk hcount
  have hdiscounted' :
      (k : ℝ) * I.c <
        X.discountedLoad P a + X.lowerWindow a := by
    simpa [K3Instance.c] using hdiscounted
  have hPnonneg : 0 ≤ I.e3 * (P.flow a : ℝ) := by
    exact mul_nonneg I.d3_pos.le (by exact_mod_cast P.flow_nonneg a)
  have hstrict :
      (k : ℝ) * I.c <
        X.roundedAggregate a + X.lowerWindow a := by
    unfold K3FractionalFlow.discountedLoad at hdiscounted'
    linarith
  exact subtraction_core X hdec a k hstrict

/-- SUB.1, connected to the graph parameters. -/
theorem subtraction_one_slot_d3
    (X : K3FractionalFlow tail head I)
    (a : A)
    (hslot : I.c < X.aggregate a) :
    I.d3 < X.aggregate a := by
  exact lt_of_le_of_lt I.e3_le_e2 hslot

/-- SUB.2, connected to `d₂=c+ρ₂`. -/
theorem subtraction_two_slots_d2
    (X : K3FractionalFlow tail head I)
    (a : A)
    (hslot : 2 * I.c < X.aggregate a) :
    I.d2 < X.aggregate a := by
  have hrhoC : I.rho2 < I.c :=
    I.rho2_lt_e3.trans_le I.e3_le_e2
  have hd2 : I.d2 = I.c + I.rho2 := by
    unfold K3Instance.rho2 K3Instance.c
    ring
  rw [hd2]
  linarith

/-- The exact `m ≥ 2` comparison `2e₃ ≤ c`. -/
theorem two_e3_le_c_of_two_le_m
    (hm : (2 : ℤ) ≤ I.m) :
    2 * I.e3 ≤ I.c := by
  have hmreal : (2 : ℝ) ≤ (I.m : ℝ) := by exact_mod_cast hm
  have hcEq : I.c = (I.m : ℝ) * I.e3 := rfl
  rw [hcEq]
  exact mul_le_mul_of_nonneg_right hmreal I.d3_pos.le

/-- SUB.3, the two-slot triple threshold in the `m ≥ 2` regime. -/
theorem subtraction_two_slots_triple_m_ge_two
    (X : K3FractionalFlow tail head I)
    (a : A) (hm : (2 : ℤ) ≤ I.m)
    (hslot : 2 * I.c < X.aggregate a) :
    I.d2 + I.d3 < X.aggregate a := by
  have h2e3 := two_e3_le_c_of_two_le_m (I := I) hm
  have hrho := I.rho2_lt_e3
  have hd2 : I.d2 = I.c + I.rho2 := by
    unfold K3Instance.rho2 K3Instance.c
    ring
  have hd3 : I.d3 = I.e3 := rfl
  rw [hd2, hd3]
  nlinarith

/-- SUB.4, the three-slot triple threshold in every regime. -/
theorem subtraction_three_slots_triple
    (X : K3FractionalFlow tail head I)
    (a : A)
    (hslot : 3 * I.c < X.aggregate a) :
    I.d2 + I.d3 < X.aggregate a := by
  have hrho := I.rho2_lt_e3
  have he3c : I.e3 ≤ I.c := by
    simpa [K3Instance.c] using I.e3_le_e2
  have hd2 : I.d2 = I.c + I.rho2 := by
    unfold K3Instance.rho2 K3Instance.c
    ring
  have hd3 : I.d3 = I.e3 := rfl
  rw [hd2, hd3]
  nlinarith

/-- **K19 / SUB-T, ordinary regime.**  Tightness is for the discounted
lower system and the carrier has the ordinary lower supply. -/
theorem tightEntry_damageThresholds_m_ge_two
    (X : K3FractionalFlow tail head I)
    (hdec : ∀ i,
      PathDecomposition tail head I.source (I.terminal i)
        (I.demand i) (X.commodity i))
    (hm : (2 : ℤ) ≤ I.m)
    (P : DirectedPath tail head I.source (I.terminal 2))
    (n : A → ℤ)
    (hlo : ∀ a, X.discountedLower P a ≤ n a)
    (hdiv : ∀ v,
      div tail head n v = lowerSupply tail head I v)
    (Q : DirectedPath tail head I.source (I.terminal 0))
    (R : DirectedPath tail head I.source (I.terminal 1))
    (hdom : ∀ a, Q.flow a + R.flow a ≤ n a)
    (S : Finset V)
    (hclosed : SuccessorClosed tail head S)
    (hs : I.source ∉ S)
    (htight :
      (∑ a ∈ inCut tail head S, X.discountedLower P a) =
        (if I.terminal 0 ∈ S then I.q else 0) +
          (if I.terminal 1 ∈ S then 1 else 0)) :
    ∀ a ∈ inCut tail head S,
      (Q.flow a = 1 → R.flow a = 1 → P.flow a = 0 →
        I.d2 ≤ X.aggregate a) ∧
      (Q.flow a = 1 → R.flow a = 0 → P.flow a = 1 →
        I.d3 ≤ X.aggregate a) ∧
      (Q.flow a = 0 → R.flow a = 1 → P.flow a = 1 →
        I.d2 + I.d3 - I.d1 ≤ X.aggregate a) ∧
      (Q.flow a = 1 → R.flow a = 1 → P.flow a = 1 →
        I.d2 + I.d3 ≤ X.aggregate a) := by
  have htightArc :=
    unitsOfN_tight_entry n (X.discountedLower P) hlo hdiv
      S hclosed hs htight
  intro a ha
  have heq := htightArc a ha
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hQ hR _hP
    have hcount : 2 ≤ X.discountedLower P a := by
      have := hdom a
      omega
    have hslot :=
      subtraction_of_discountedLower X hdec P a 2 (by omega) hcount
    exact (subtraction_two_slots_d2 X a hslot).le
  · intro hQ _hR _hP
    have hcount : 1 ≤ X.discountedLower P a := by
      have := hdom a
      have hRnonneg := R.flow_nonneg a
      omega
    have hslot :=
      subtraction_of_discountedLower X hdec P a 1 (by omega) hcount
    exact (subtraction_one_slot_d3 X a (by simpa using hslot)).le
  · intro _hQ hR _hP
    have hcount : 1 ≤ X.discountedLower P a := by
      have := hdom a
      have hQnonneg := Q.flow_nonneg a
      omega
    have hslot :=
      subtraction_of_discountedLower X hdec P a 1 (by omega) hcount
    have hd3 :=
      subtraction_one_slot_d3 X a (by simpa using hslot)
    have hle : I.d2 + I.d3 - I.d1 ≤ I.d3 := by
      linarith [I.d2_le_d1]
    exact hle.trans hd3.le
  · intro hQ hR _hP
    have hcount : 2 ≤ X.discountedLower P a := by
      have := hdom a
      omega
    have hslot :=
      subtraction_of_discountedLower X hdec P a 2 (by omega) hcount
    exact
      (subtraction_two_slots_triple_m_ge_two X a hm hslot).le

/-- **K19 / SUB-T, absorbed `m = 1` regime.**  Tightness is for the
undiscounted lower count and the absorbed supply; all three selected units
are dominated by the absorbed carrier. -/
theorem tightEntry_damageThresholds_m_eq_one
    (X : K3FractionalFlow tail head I)
    (hdec : ∀ i,
      PathDecomposition tail head I.source (I.terminal i)
        (I.demand i) (X.commodity i))
    (_hm : I.m = 1)
    (tilde : A → ℤ)
    (hlo : ∀ a, X.undiscountedLower a ≤ tilde a)
    (hdiv : ∀ v,
      div tail head tilde v = absorbedSupply tail head I v)
    (Q : DirectedPath tail head I.source (I.terminal 0))
    (R : DirectedPath tail head I.source (I.terminal 1))
    (P : DirectedPath tail head I.source (I.terminal 2))
    (hdom : ∀ a,
      Q.flow a + R.flow a + P.flow a ≤ tilde a)
    (S : Finset V)
    (hclosed : SuccessorClosed tail head S)
    (hs : I.source ∉ S)
    (htight :
      (∑ a ∈ inCut tail head S, X.undiscountedLower a) =
        (if I.terminal 0 ∈ S then I.q else 0) +
          (if I.terminal 1 ∈ S then 1 else 0) +
          (if I.terminal 2 ∈ S then 1 else 0)) :
    ∀ a ∈ inCut tail head S,
      (Q.flow a = 1 → R.flow a = 1 → P.flow a = 0 →
        I.d2 ≤ X.aggregate a) ∧
      (Q.flow a = 1 → R.flow a = 0 → P.flow a = 1 →
        I.d3 ≤ X.aggregate a) ∧
      (Q.flow a = 0 → R.flow a = 1 → P.flow a = 1 →
        I.d2 + I.d3 - I.d1 ≤ X.aggregate a) ∧
      (Q.flow a = 1 → R.flow a = 1 → P.flow a = 1 →
        I.d2 + I.d3 ≤ X.aggregate a) := by
  have htightRaw :
      (∑ a ∈ inCut tail head S, X.undiscountedLower a) =
        -∑ v ∈ S, absorbedSupply tail head I v := by
    rw [absorbedSupply_sum_of_source_not_mem S hs, htight]
    ring
  have htightArc :=
    units_of_n_tight tail head tilde X.undiscountedLower
      (absorbedSupply tail head I) S hdiv hclosed hlo htightRaw
  intro a ha
  have heq := htightArc a ha
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hQ hR _hP
    have hcount : 2 ≤ X.undiscountedLower a := by
      have := hdom a
      have hPnonneg := P.flow_nonneg a
      omega
    have hslot :=
      subtraction_of_undiscountedLower X hdec a 2 (by omega) hcount
    exact (subtraction_two_slots_d2 X a hslot).le
  · intro hQ _hR hP
    have hcount : 1 ≤ X.undiscountedLower a := by
      have := hdom a
      have hRnonneg := R.flow_nonneg a
      omega
    have hslot :=
      subtraction_of_undiscountedLower X hdec a 1 (by omega) hcount
    exact (subtraction_one_slot_d3 X a (by simpa using hslot)).le
  · intro _hQ hR hP
    have hcount : 1 ≤ X.undiscountedLower a := by
      have := hdom a
      have hQnonneg := Q.flow_nonneg a
      omega
    have hslot :=
      subtraction_of_undiscountedLower X hdec a 1 (by omega) hcount
    have hd3 :=
      subtraction_one_slot_d3 X a (by simpa using hslot)
    have hle : I.d2 + I.d3 - I.d1 ≤ I.d3 := by
      linarith [I.d2_le_d1]
    exact hle.trans hd3.le
  · intro hQ hR hP
    have hcount : 3 ≤ X.undiscountedLower a := by
      have := hdom a
      omega
    have hslot :=
      subtraction_of_undiscountedLower X hdec a 3 (by omega) hcount
    exact (subtraction_three_slots_triple X a hslot).le

end Msverify

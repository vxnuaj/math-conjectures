/-
# WindowAlgebra.lean — Stage 1 / F08 and F09

All scalar statements are over the reals, matching the manuscript.  The
final `k3_window_certificate` theorem quantifies over every graph arc and
connects the scalar calculations to the fixed commodity decomposition via
the explicit F02 path-decomposition interface.
-/
import Msverify.Foundations.FlowBasics

namespace Msverify.FoundationWindow

variable {q c e3 rho1 rho2 p1 p2 x3 : ℝ}

/-- Scalar form of `x'`. -/
def rounded (q c p1 p2 x3 : ℝ) : ℝ :=
  q * c * p1 + c * p2 + x3

/-- Scalar form of the true aggregate load `x`. -/
def total (q c rho1 rho2 p1 p2 x3 : ℝ) : ℝ :=
  (q * c + rho1) * p1 + (c + rho2) * p2 + x3

/-- Upper window `w`. -/
def upper (rho1 rho2 p1 p2 : ℝ) : ℝ :=
  max (rho2 * (1 - p2) - rho1 * p1) 0

/-- Lower window `ℓ`. -/
def lower (rho1 rho2 p1 p2 : ℝ) : ℝ :=
  max (rho2 * p2 - rho1 * (1 - p1)) 0

/-- Scalar undiscounted lower count. -/
noncomputable def lowerCount
    (q c rho1 rho2 p1 p2 x3 : ℝ) : ℤ :=
  ⌈max 0
      (rounded q c p1 p2 x3 + lower rho1 rho2 p1 p2 - c) / c⌉

/-- Scalar undiscounted upper count. -/
noncomputable def upperCount
    (q c rho1 rho2 p1 p2 x3 : ℝ) : ℤ :=
  max
    ⌊(rounded q c p1 p2 x3 + c - upper rho1 rho2 p1 p2) / c⌋ 0

theorem lower_nonneg : 0 ≤ lower rho1 rho2 p1 p2 :=
  le_max_right _ _

theorem upper_nonneg : 0 ≤ upper rho1 rho2 p1 p2 :=
  le_max_right _ _

/-- AL.2, lower side. -/
theorem lower_le (hrho1 : 0 ≤ rho1) (hrho2 : 0 ≤ rho2)
    (hp1 : p1 ≤ 1) (hp2 : 0 ≤ p2) :
    lower rho1 rho2 p1 p2 ≤ rho2 * p2 := by
  unfold lower
  apply max_le
  · nlinarith [mul_nonneg hrho1 (sub_nonneg.mpr hp1)]
  · exact mul_nonneg hrho2 hp2

/-- AL.2, upper side. -/
theorem upper_le (hrho1 : 0 ≤ rho1) (hrho2 : 0 ≤ rho2)
    (hp1 : 0 ≤ p1) (hp2 : p2 ≤ 1) :
    upper rho1 rho2 p1 p2 ≤ rho2 * (1 - p2) := by
  unfold upper
  apply max_le
  · nlinarith [mul_nonneg hrho1 hp1]
  · exact mul_nonneg hrho2 (sub_nonneg.mpr hp2)

/-- AL.3 identity. -/
theorem total_sub_rounded :
    total q c rho1 rho2 p1 p2 x3 - rounded q c p1 p2 x3 =
      rho1 * p1 + rho2 * p2 := by
  unfold total rounded
  ring

/-- In the `q=1` regime the lower-window nonlinearity has an exact
two-linear-piece form:

`x' + ell = max x' (x - rho1)`.

No sign hypotheses are needed for this identity. -/
theorem rounded_add_lower_eq_max_total_sub_rho1 :
    rounded 1 c p1 p2 x3 + lower rho1 rho2 p1 p2 =
      max (rounded 1 c p1 p2 x3)
        (total 1 c rho1 rho2 p1 p2 x3 - rho1) := by
  have hid :
      total 1 c rho1 rho2 p1 p2 x3 - rho1 =
        rounded 1 c p1 p2 x3 +
          (rho2 * p2 - rho1 * (1 - p1)) := by
    unfold total rounded
    ring
  unfold lower
  by_cases hz : 0 ≤ rho2 * p2 - rho1 * (1 - p1)
  · rw [max_eq_left hz, hid]
    rw [max_eq_right (by linarith)]
  · have hz' : rho2 * p2 - rho1 * (1 - p1) ≤ 0 :=
      le_of_not_ge hz
    rw [max_eq_right hz', hid]
    rw [max_eq_left (by linarith)]
    ring

/-- AL.3 interval. -/
theorem total_sub_rounded_bounds
    (hrho1 : 0 ≤ rho1) (hrho2 : 0 ≤ rho2)
    (hp1 : 0 ≤ p1) (hp1' : p1 ≤ 1)
    (hp2 : 0 ≤ p2) (hp2' : p2 ≤ 1) :
    0 ≤ total q c rho1 rho2 p1 p2 x3 -
          rounded q c p1 p2 x3 ∧
      total q c rho1 rho2 p1 p2 x3 -
          rounded q c p1 p2 x3 ≤ rho1 + rho2 := by
  rw [total_sub_rounded]
  constructor
  · exact add_nonneg (mul_nonneg hrho1 hp1) (mul_nonneg hrho2 hp2)
  · have h1 : rho1 * p1 ≤ rho1 := by
      nlinarith [mul_nonneg hrho1 (sub_nonneg.mpr hp1')]
    have h2 : rho2 * p2 ≤ rho2 := by
      nlinarith [mul_nonneg hrho2 (sub_nonneg.mpr hp2')]
    linarith

/-- AL.4. -/
theorem rho2_le_upper_add :
    rho2 ≤ upper rho1 rho2 p1 p2 + rho1 * p1 + rho2 * p2 := by
  have h := le_max_left (rho2 * (1 - p2) - rho1 * p1) 0
  unfold upper
  nlinarith

/-- Strengthened AL.5 used by AL.6. -/
theorem rounded_add_lower_add_le
    (hrho1 : 0 ≤ rho1) (hrho2 : 0 ≤ rho2)
    (hp1 : 0 ≤ p1) (hp1' : p1 ≤ 1) (hp2 : 0 ≤ p2) :
    rounded q c p1 p2 x3 + lower rho1 rho2 p1 p2 + rho1 * p1
      ≤ total q c rho1 rho2 p1 p2 x3 := by
  have hid := total_sub_rounded
    (q := q) (c := c) (rho1 := rho1) (rho2 := rho2)
    (p1 := p1) (p2 := p2) (x3 := x3)
  have h1 : 0 ≤ rho1 * (1 - p1) :=
    mul_nonneg hrho1 (sub_nonneg.mpr hp1')
  have h2 : 0 ≤ rho2 * p2 := mul_nonneg hrho2 hp2
  rcases max_cases (rho2 * p2 - rho1 * (1 - p1)) 0 with
      ⟨heq, _⟩ | ⟨heq, _⟩
  · unfold lower
    rw [heq]
    nlinarith
  · unfold lower
    rw [heq]
    nlinarith

/-- AL.5. -/
theorem rounded_add_lower_le
    (hrho1 : 0 ≤ rho1) (hrho2 : 0 ≤ rho2)
    (hp1 : 0 ≤ p1) (hp1' : p1 ≤ 1) (hp2 : 0 ≤ p2) :
    rounded q c p1 p2 x3 + lower rho1 rho2 p1 p2
      ≤ total q c rho1 rho2 p1 p2 x3 := by
  have h := rounded_add_lower_add_le
    (q := q) (c := c) (x3 := x3)
    hrho1 hrho2 hp1 hp1' hp2
  nlinarith [mul_nonneg hrho1 hp1]

/-- AL.6: the lower count is nonnegative. -/
theorem lowerCount_nonneg (hc : 0 < c) :
    0 ≤ lowerCount q c rho1 rho2 p1 p2 x3 := by
  rw [lowerCount]
  apply Int.ceil_nonneg
  exact div_nonneg (le_max_left _ _) hc.le

/-- AL.6, including the sharper bound, on the exact support of `n⁰_lo`. -/
theorem lowerCount_support_bounds
    (hrho1 : 0 ≤ rho1) (hrho2 : 0 ≤ rho2)
    (hp1 : 0 ≤ p1) (hp1' : p1 ≤ 1) (hp2 : 0 ≤ p2)
    (hc : 0 < c)
    (hsupport : lowerCount q c rho1 rho2 p1 p2 x3 ≠ 0) :
    (lowerCount q c rho1 rho2 p1 p2 x3 : ℝ) <
        (rounded q c p1 p2 x3 + lower rho1 rho2 p1 p2) / c ∧
      (rounded q c p1 p2 x3 + lower rho1 rho2 p1 p2) / c ≤
        total q c rho1 rho2 p1 p2 x3 / c ∧
      (lowerCount q c rho1 rho2 p1 p2 x3 : ℝ) <
        total q c rho1 rho2 p1 p2 x3 / c ∧
      (lowerCount q c rho1 rho2 p1 p2 x3 : ℝ) <
        (total q c rho1 rho2 p1 p2 x3 - rho1 * p1) / c := by
  have hcountNonneg := lowerCount_nonneg
    (q := q) (rho1 := rho1) (rho2 := rho2)
    (p1 := p1) (p2 := p2) (x3 := x3) hc
  have hcountPos :
      0 < lowerCount q c rho1 rho2 p1 p2 x3 := by
    omega
  let z :=
    max 0 (rounded q c p1 p2 x3 + lower rho1 rho2 p1 p2 - c) / c
  have hzPos : 0 < z := by
    apply Int.ceil_pos.mp
    simpa [z, lowerCount] using hcountPos
  have hnum :
      0 < rounded q c p1 p2 x3 + lower rho1 rho2 p1 p2 - c := by
    have hmax :
        0 < max 0
          (rounded q c p1 p2 x3 + lower rho1 rho2 p1 p2 - c) := by
      rcases div_pos_iff.mp hzPos with hpositive | hnegative
      · exact hpositive.1
      · exfalso
        linarith [hnegative.2, hc]
    simpa using hmax
  have hceil := Int.ceil_lt_add_one z
  have hz :
      z =
        (rounded q c p1 p2 x3 + lower rho1 rho2 p1 p2 - c) / c := by
    dsimp [z]
    rw [max_eq_right (le_of_lt hnum)]
  have hfirst :
      (lowerCount q c rho1 rho2 p1 p2 x3 : ℝ) <
        (rounded q c p1 p2 x3 + lower rho1 rho2 p1 p2) / c := by
    rw [lowerCount]
    rw [max_eq_right (le_of_lt hnum)]
    have hone :
        (rounded q c p1 p2 x3 + lower rho1 rho2 p1 p2 - c) / c + 1 =
          (rounded q c p1 p2 x3 + lower rho1 rho2 p1 p2) / c := by
      field_simp [ne_of_gt hc]
      ring
    rw [hz, hone] at hceil
    exact hceil
  have hkey := rounded_add_lower_add_le
    (q := q) (c := c) (x3 := x3)
    hrho1 hrho2 hp1 hp1' hp2
  have hmiddle :
      (rounded q c p1 p2 x3 + lower rho1 rho2 p1 p2) / c ≤
        total q c rho1 rho2 p1 p2 x3 / c := by
    gcongr
    linarith [hkey, mul_nonneg hrho1 hp1]
  have hsharper :
      (lowerCount q c rho1 rho2 p1 p2 x3 : ℝ) <
        (total q c rho1 rho2 p1 p2 x3 - rho1 * p1) / c := by
    refine hfirst.trans_le ?_
    gcongr
    linarith
  exact ⟨hfirst, hmiddle, hfirst.trans_le hmiddle, hsharper⟩

/-- AL.7(a). -/
theorem rho1p1_le_total
    (hrho1 : 0 ≤ rho1) (hrho2 : 0 ≤ rho2)
    (hq : 1 ≤ q) (hc : 0 < c)
    (hp1 : 0 ≤ p1) (hp2 : 0 ≤ p2) (hx3 : 0 ≤ x3) :
    rho1 * p1 ≤ total q c rho1 rho2 p1 p2 x3 := by
  unfold total
  nlinarith [mul_nonneg hrho2 hp2, mul_nonneg hc.le hp2,
    mul_nonneg (mul_nonneg (by linarith : 0 ≤ q) hc.le) hp1]

/-- AL.7(b), stated in its positive-window form. -/
theorem upper_pos_of_total_lt_rho2
    (hq : 1 ≤ q) (hc : 0 < c)
    (hp1 : 0 ≤ p1) (hp2 : 0 ≤ p2)
    (hx3 : 0 ≤ x3)
    (hthin : total q c rho1 rho2 p1 p2 x3 < rho2) :
    0 < upper rho1 rho2 p1 p2 := by
  have hrounded : 0 ≤ rounded q c p1 p2 x3 := by
    have hqc : 0 ≤ q * c :=
      mul_nonneg (by linarith) hc.le
    have hfirst : 0 ≤ q * c * p1 :=
      mul_nonneg hqc hp1
    have hsecond : 0 ≤ c * p2 :=
      mul_nonneg hc.le hp2
    unfold rounded
    exact add_nonneg (add_nonneg hfirst hsecond) hx3
  have hid := total_sub_rounded
    (q := q) (c := c) (rho1 := rho1) (rho2 := rho2)
    (p1 := p1) (p2 := p2) (x3 := x3)
  have hstep : 0 < rho2 * (1 - p2) - rho1 * p1 := by
    nlinarith
  unfold upper
  rw [max_eq_left hstep.le]
  exact hstep

/-- AL8(a), first equivalence. -/
theorem upperCount_eq_zero_iff (hc : 0 < c) :
    upperCount q c rho1 rho2 p1 p2 x3 = 0 ↔
      rounded q c p1 p2 x3 < upper rho1 rho2 p1 p2 := by
  rw [upperCount, max_eq_right_iff, Int.floor_le_iff]
  norm_num
  rw [div_lt_one hc]
  constructor <;> intro h <;> linarith

/-- AL8(a), `x'<w → x<ρ₂`. -/
theorem ultrathin_forward
    (hq : 1 ≤ q) (hc : 0 < c)
    (hp1 : 0 ≤ p1) (hp2 : 0 ≤ p2) (hx3 : 0 ≤ x3)
    (h : rounded q c p1 p2 x3 < upper rho1 rho2 p1 p2) :
    total q c rho1 rho2 p1 p2 x3 < rho2 := by
  have hrounded : 0 ≤ rounded q c p1 p2 x3 := by
    unfold rounded
    nlinarith [mul_nonneg (mul_nonneg (by linarith : 0 ≤ q) hc.le) hp1,
      mul_nonneg hc.le hp2]
  have hid := total_sub_rounded
    (q := q) (c := c) (rho1 := rho1) (rho2 := rho2)
    (p1 := p1) (p2 := p2) (x3 := x3)
  rcases max_cases (rho2 * (1 - p2) - rho1 * p1) 0 with
      ⟨heq, _⟩ | ⟨heq, _⟩
  · unfold upper at h
    rw [heq] at h
    nlinarith
  · unfold upper at h
    rw [heq] at h
    linarith

/-- AL8(a), `x<ρ₂ → x'<w`. -/
theorem ultrathin_reverse
    (hq : 1 ≤ q) (hc : 0 < c)
    (hp1 : 0 ≤ p1) (hp2 : 0 ≤ p2)
    (hx3 : 0 ≤ x3)
    (h : total q c rho1 rho2 p1 p2 x3 < rho2) :
    rounded q c p1 p2 x3 < upper rho1 rho2 p1 p2 := by
  have hw := upper_pos_of_total_lt_rho2
    hq hc hp1 hp2 hx3 h
  have hargument :
      0 < rho2 * (1 - p2) - rho1 * p1 := by
    unfold upper at hw
    by_contra hnot
    have hzero :
        max (rho2 * (1 - p2) - rho1 * p1) 0 = 0 :=
      max_eq_right (le_of_not_gt hnot)
    rw [hzero] at hw
    linarith
  have heq :
      upper rho1 rho2 p1 p2 =
        rho2 * (1 - p2) - rho1 * p1 := by
    unfold upper
    rw [max_eq_left hargument.le]
  have hid := total_sub_rounded
    (q := q) (c := c) (rho1 := rho1) (rho2 := rho2)
    (p1 := p1) (p2 := p2) (x3 := x3)
  rw [heq]
  nlinarith

/-- Sharpened AL8(b,c): thinness forces `n⁰_lo=0` whenever `e₃≤c`;
this includes both `m≥2` and `m=1`. -/
theorem thin_lowerCount_eq_zero
    (hrho1 : 0 ≤ rho1) (hrho2 : 0 ≤ rho2)
    (hp1 : 0 ≤ p1) (hp1' : p1 ≤ 1) (hp2 : 0 ≤ p2)
    (hc : 0 < c) (he3c : e3 ≤ c)
    (hthin : total q c rho1 rho2 p1 p2 x3 < e3) :
    lowerCount q c rho1 rho2 p1 p2 x3 = 0 := by
  have hle := rounded_add_lower_le
    (q := q) (c := c) (x3 := x3)
    hrho1 hrho2 hp1 hp1' hp2
  have hnum :
      rounded q c p1 p2 x3 + lower rho1 rho2 p1 p2 - c < 0 := by
    linarith
  rw [lowerCount]
  rw [max_eq_left (le_of_lt hnum)]
  norm_num

end Msverify.FoundationWindow

namespace Msverify

open FoundationWindow

variable {V A : Type*} [Fintype V] [Fintype A]
variable [DecidableEq V] [DecidableEq A]
variable {tail head : A → V}
variable {I : K3Instance tail head}

omit [Fintype V] in
theorem K3FractionalFlow.normalized_nonneg
    (X : K3FractionalFlow tail head I) (i : Commodity3) (a : A) :
    0 ≤ X.normalized i a := by
  rw [K3FractionalFlow.normalized]
  exact div_nonneg (X.nonneg i a) (I.demand_pos i).le

omit [Fintype V] in
theorem K3FractionalFlow.normalized_le_one
    (X : K3FractionalFlow tail head I)
    (hdec : ∀ i,
      PathDecomposition tail head I.source (I.terminal i)
        (I.demand i) (X.commodity i))
    (i : Commodity3) (a : A) :
    X.normalized i a ≤ 1 := by
  rw [K3FractionalFlow.normalized, div_le_one (I.demand_pos i)]
  exact PathDecomposition.flow_le_value
    (tail := tail) (head := head) (hdec i) a

omit [Fintype V] in
theorem K3FractionalFlow.commodity_eq_demand_mul_normalized
    (X : K3FractionalFlow tail head I) (i : Commodity3) (a : A) :
    X.commodity i a = I.demand i * X.normalized i a := by
  rw [K3FractionalFlow.normalized]
  field_simp [ne_of_gt (I.demand_pos i)]

omit [Fintype V] in
theorem K3FractionalFlow.aggregate_eq_total
    (X : K3FractionalFlow tail head I) (a : A) :
    X.aggregate a =
      total (I.q : ℝ) I.c I.rho1 I.rho2
        (X.normalized 0 a) (X.normalized 1 a) (X.commodity 2 a) := by
  rw [K3FractionalFlow.aggregate]
  simp [Fin.sum_univ_succ]
  rw [X.commodity_eq_demand_mul_normalized 0 a,
    X.commodity_eq_demand_mul_normalized 1 a]
  unfold total K3Instance.rho1 K3Instance.rho2 K3Instance.e1
    K3Instance.c K3Instance.d1 K3Instance.d2
  ring

omit [Fintype V] in
theorem K3FractionalFlow.roundedAggregate_eq_rounded
    (X : K3FractionalFlow tail head I) (a : A) :
    X.roundedAggregate a =
      rounded (I.q : ℝ) I.c
        (X.normalized 0 a) (X.normalized 1 a) (X.commodity 2 a) := by
  unfold K3FractionalFlow.roundedAggregate rounded K3Instance.e1
    K3Instance.c
  ring

omit [Fintype V] in
theorem K3FractionalFlow.lowerWindow_eq_lower
    (X : K3FractionalFlow tail head I) (a : A) :
    X.lowerWindow a =
      lower I.rho1 I.rho2
        (X.normalized 0 a) (X.normalized 1 a) := rfl

omit [Fintype V] in
/-- Graph-level specialization of
`rounded_add_lower_eq_max_total_sub_rho1`. -/
theorem K3FractionalFlow.rounded_add_lower_eq_max_of_q_one
    (X : K3FractionalFlow tail head I)
    (hq : I.q = 1) (a : A) :
    X.roundedAggregate a + X.lowerWindow a =
      max (X.roundedAggregate a) (X.aggregate a - I.rho1) := by
  rw [X.aggregate_eq_total, X.roundedAggregate_eq_rounded,
    X.lowerWindow_eq_lower, hq]
  norm_num
  exact rounded_add_lower_eq_max_total_sub_rho1

omit [Fintype V] in
theorem K3FractionalFlow.upperWindow_eq_upper
    (X : K3FractionalFlow tail head I) (a : A) :
    X.upperWindow a =
      upper I.rho1 I.rho2
        (X.normalized 0 a) (X.normalized 1 a) := rfl

/-- D0.6's monotonicity observation: discounting by the fixed third path
cannot increase the lower integer window. -/
theorem K3FractionalFlow.discountedLower_le_undiscountedLower
    (X : K3FractionalFlow tail head I)
    (p3 : DirectedPath tail head I.source (I.terminal 2))
    (a : A) :
    X.discountedLower p3 a ≤ X.undiscountedLower a := by
  unfold K3FractionalFlow.discountedLower
    K3FractionalFlow.undiscountedLower
    K3FractionalFlow.discountedLoad
  apply Int.ceil_mono
  have hc : 0 < I.c := I.e2_pos
  have hp : (0 : ℝ) ≤ p3.flow a := by
    exact_mod_cast p3.flow_nonneg a
  have he3 : 0 ≤ I.e3 := I.d3_pos.le
  gcongr
  nlinarith [mul_nonneg he3 hp]

/-- Exact graph-level bundle for AL.1–AL.7 and sharpened AL8. -/
structure K3WindowCertificate
    (X : K3FractionalFlow tail head I) : Prop where
  normalized_bounds :
    ∀ i a, 0 ≤ X.normalized i a ∧ X.normalized i a ≤ 1
  commodity3_bound :
    ∀ a, 0 ≤ X.commodity 2 a ∧ X.commodity 2 a ≤ I.e3
  lower_bounds :
    ∀ a,
      0 ≤ X.lowerWindow a ∧
      X.lowerWindow a ≤ I.rho2 * X.normalized 1 a ∧
      X.lowerWindow a ≤ I.rho2
  upper_bounds :
    ∀ a,
      0 ≤ X.upperWindow a ∧
      X.upperWindow a ≤ I.rho2 * (1 - X.normalized 1 a) ∧
      X.upperWindow a ≤ I.rho2
  load_difference :
    ∀ a,
      X.aggregate a - X.roundedAggregate a =
        I.rho1 * X.normalized 0 a +
          I.rho2 * X.normalized 1 a
  load_difference_bounds :
    ∀ a,
      0 ≤ X.aggregate a - X.roundedAggregate a ∧
      X.aggregate a - X.roundedAggregate a ≤ I.rho1 + I.rho2
  upper_compensation :
    ∀ a,
      I.rho2 ≤ X.upperWindow a +
        I.rho1 * X.normalized 0 a +
        I.rho2 * X.normalized 1 a
  lower_absorption :
    ∀ a,
      X.roundedAggregate a + X.lowerWindow a ≤ X.aggregate a
  lower_support :
    ∀ a, X.undiscountedLower a ≠ 0 →
      (X.undiscountedLower a : ℝ) <
        (X.roundedAggregate a + X.lowerWindow a) / I.c ∧
      (X.roundedAggregate a + X.lowerWindow a) / I.c ≤
        X.aggregate a / I.c ∧
      (X.undiscountedLower a : ℝ) <
        X.aggregate a / I.c ∧
      (X.undiscountedLower a : ℝ) <
        (X.aggregate a - I.rho1 * X.normalized 0 a) / I.c
  demand1_component :
    ∀ a, I.rho1 * X.normalized 0 a ≤ X.aggregate a
  small_load_has_upper_window :
    ∀ a, X.aggregate a < I.rho2 → 0 < X.upperWindow a
  upper_zero_equiv :
    ∀ a,
      (X.undiscountedUpper a = 0 ↔
        X.roundedAggregate a < X.upperWindow a) ∧
      (X.roundedAggregate a < X.upperWindow a ↔
        X.aggregate a < I.rho2)
  thin_lower_zero :
    ∀ a, X.Thin a → X.undiscountedLower a = 0

/-- F08/F09 completion theorem.  F02 is the only explicit premise beyond
the fixed F01 data. -/
theorem k3_window_certificate
    (X : K3FractionalFlow tail head I)
    (hdec : ∀ i,
      PathDecomposition tail head I.source (I.terminal i)
        (I.demand i) (X.commodity i)) :
    K3WindowCertificate X := by
  have hq : (1 : ℝ) ≤ (I.q : ℝ) := by
    exact_mod_cast I.one_le_q
  have hc : 0 < I.c := I.e2_pos
  have hrho1 : 0 ≤ I.rho1 := I.rho1_nonneg
  have hrho1c : I.rho1 < I.c := I.rho1_lt_c
  have hrho2 : 0 ≤ I.rho2 := I.rho2_nonneg
  have hrho2c : I.rho2 < I.c :=
    I.rho2_lt_e3.trans_le I.e3_le_e2
  have he3c : I.e3 ≤ I.c := I.e3_le_e2
  refine
    { normalized_bounds := ?_
      commodity3_bound := ?_
      lower_bounds := ?_
      upper_bounds := ?_
      load_difference := ?_
      load_difference_bounds := ?_
      upper_compensation := ?_
      lower_absorption := ?_
      lower_support := ?_
      demand1_component := ?_
      small_load_has_upper_window := ?_
      upper_zero_equiv := ?_
      thin_lower_zero := ?_ }
  · intro i a
    exact ⟨X.normalized_nonneg i a, X.normalized_le_one hdec i a⟩
  · intro a
    exact ⟨X.nonneg 2 a, by
      simpa [K3Instance.e3, K3Instance.d3] using
        PathDecomposition.flow_le_value
          (tail := tail) (head := head) (hdec 2) a⟩
  · intro a
    have hp1 := X.normalized_le_one hdec 0 a
    have hp2 := X.normalized_nonneg 1 a
    have hp2' := X.normalized_le_one hdec 1 a
    rw [X.lowerWindow_eq_lower]
    refine ⟨lower_nonneg, lower_le hrho1 hrho2 hp1 hp2, ?_⟩
    exact (lower_le hrho1 hrho2 hp1 hp2).trans
      (mul_le_of_le_one_right hrho2 hp2')
  · intro a
    have hp1 := X.normalized_nonneg 0 a
    have hp2 := X.normalized_le_one hdec 1 a
    rw [X.upperWindow_eq_upper]
    refine ⟨upper_nonneg, upper_le hrho1 hrho2 hp1 hp2, ?_⟩
    have hOne : 1 - X.normalized 1 a ≤ 1 := by
      linarith [X.normalized_nonneg 1 a]
    exact (upper_le hrho1 hrho2 hp1 hp2).trans
      (mul_le_of_le_one_right hrho2 hOne)
  · intro a
    rw [X.aggregate_eq_total, X.roundedAggregate_eq_rounded]
    exact total_sub_rounded
  · intro a
    rw [X.aggregate_eq_total, X.roundedAggregate_eq_rounded]
    exact total_sub_rounded_bounds hrho1 hrho2
      (X.normalized_nonneg 0 a) (X.normalized_le_one hdec 0 a)
      (X.normalized_nonneg 1 a) (X.normalized_le_one hdec 1 a)
  · intro a
    rw [X.upperWindow_eq_upper]
    exact rho2_le_upper_add
  · intro a
    rw [X.aggregate_eq_total, X.roundedAggregate_eq_rounded,
      X.lowerWindow_eq_lower]
    exact rounded_add_lower_le hrho1 hrho2
      (X.normalized_nonneg 0 a) (X.normalized_le_one hdec 0 a)
      (X.normalized_nonneg 1 a)
  · intro a hsupport
    rw [K3FractionalFlow.undiscountedLower,
      X.roundedAggregate_eq_rounded, X.lowerWindow_eq_lower] at hsupport
    rw [X.aggregate_eq_total, X.roundedAggregate_eq_rounded,
      X.lowerWindow_eq_lower]
    exact lowerCount_support_bounds hrho1 hrho2
      (X.normalized_nonneg 0 a) (X.normalized_le_one hdec 0 a)
      (X.normalized_nonneg 1 a) hc hsupport
  · intro a
    rw [X.aggregate_eq_total]
    exact rho1p1_le_total hrho1 hrho2 hq hc
      (X.normalized_nonneg 0 a) (X.normalized_nonneg 1 a)
      (X.nonneg 2 a)
  · intro a hsmall
    rw [X.aggregate_eq_total] at hsmall
    rw [X.upperWindow_eq_upper]
    exact upper_pos_of_total_lt_rho2 hq hc
      (X.normalized_nonneg 0 a) (X.normalized_nonneg 1 a)
      (X.nonneg 2 a) hsmall
  · intro a
    constructor
    · rw [K3FractionalFlow.undiscountedUpper,
        X.roundedAggregate_eq_rounded, X.upperWindow_eq_upper]
      exact upperCount_eq_zero_iff hc
    · rw [X.aggregate_eq_total, X.roundedAggregate_eq_rounded,
        X.upperWindow_eq_upper]
      constructor
      · intro hrounded
        exact ultrathin_forward hq hc
            (X.normalized_nonneg 0 a) (X.normalized_nonneg 1 a)
            (X.nonneg 2 a) hrounded
      · intro htotal
        exact ultrathin_reverse hq hc
          (X.normalized_nonneg 0 a) (X.normalized_nonneg 1 a)
          (X.nonneg 2 a) htotal
  · intro a hthin
    rw [K3FractionalFlow.Thin, K3Instance.d3,
      X.aggregate_eq_total] at hthin
    rw [K3FractionalFlow.undiscountedLower,
      X.roundedAggregate_eq_rounded, X.lowerWindow_eq_lower]
    exact thin_lowerCount_eq_zero hrho1 hrho2
      (X.normalized_nonneg 0 a) (X.normalized_le_one hdec 0 a)
      (X.normalized_nonneg 1 a) hc he3c hthin

end Msverify

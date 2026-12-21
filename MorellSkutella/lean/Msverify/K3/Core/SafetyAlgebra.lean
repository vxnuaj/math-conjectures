/-
# SafetyAlgebra.lean — Layer 3: scalar window algebra

Manuscript correspondence: MANUSCRIPT.md §2 (Lemma AL, AL8) and §8
(Theorem SUB). All quantities are per-arc scalars over ℚ; the graph plays
no role here. Every sign/ordering assumption is an explicit hypothesis —
nothing is inherited from prose (audit Part II).

Chain encoding (D0.5): `e3 = d3`, `c = e2`, `d2 = c + ρ2`, `d1 = q*c + ρ1`,
with `1 ≤ q`, `0 ≤ ρ1 < c`, `0 < ρ2 < e3 ≤ c` (open regime). The `m ≥ 2`
regime enters only via `2*e3 ≤ c`.

Arc encoding (D0.6): `0 ≤ p1 ≤ 1`, `0 ≤ p2 ≤ 1`, `0 ≤ x3 ≤ e3`;
`x' = q*c*p1 + c*p2 + x3`, `x = (q*c+ρ1)*p1 + (c+ρ2)*p2 + x3`,
`w = max (ρ2*(1−p2) − ρ1*p1) 0`, `ℓ = max (ρ2*p2 − ρ1*(1−p1)) 0`.

Imported Mathlib results: `Int.ceil_lt_add_one`, `le_max_left`, `max_le`,
`max_cases`, `max_eq_left`, `div_le_self`, `lt_div_iff₀`,
`lt_of_mul_lt_mul_right`; tactics `linarith`/`nlinarith`/`gcongr`.

Exactly equivalent to the manuscript statements: YES, with the
manuscript's per-arc quantifier stripped (these are the pointwise bodies;
arcwise versions follow by instantiation).
-/
import Mathlib

namespace Msverify.Safety

variable {q c e3 ρ1 ρ2 p1 p2 x3 : ℚ}

/-- `x'` (rounded load) of D0.6. -/
def xP (q c p1 p2 x3 : ℚ) : ℚ := q * c * p1 + c * p2 + x3

/-- `x` (true load) of D0.3/D0.6. -/
def xTot (q c ρ1 ρ2 p1 p2 x3 : ℚ) : ℚ :=
  (q * c + ρ1) * p1 + (c + ρ2) * p2 + x3

/-- upper window `w` of D0.6. -/
def wWin (ρ1 ρ2 p1 p2 : ℚ) : ℚ := max (ρ2 * (1 - p2) - ρ1 * p1) 0

/-- lower window `ℓ` of D0.6. -/
def lWin (ρ1 ρ2 p1 p2 : ℚ) : ℚ := max (ρ2 * p2 - ρ1 * (1 - p1)) 0

/-- AL.2 (ℓ-side): `ℓ ≤ ρ2 * p2`. -/
theorem lWin_le (hρ1 : 0 ≤ ρ1) (hρ2 : 0 ≤ ρ2)
    (hp1 : p1 ≤ 1) (hp2 : 0 ≤ p2) :
    lWin ρ1 ρ2 p1 p2 ≤ ρ2 * p2 := by
  unfold lWin
  apply max_le
  · nlinarith
  · positivity

/-- AL.2 (w-side): `w ≤ ρ2 * (1 − p2)`. -/
theorem wWin_le (hρ1 : 0 ≤ ρ1) (hρ2 : 0 ≤ ρ2)
    (hp1 : 0 ≤ p1) (hp2 : p2 ≤ 1) :
    wWin ρ1 ρ2 p1 p2 ≤ ρ2 * (1 - p2) := by
  unfold wWin
  apply max_le
  · nlinarith
  · nlinarith

/-- AL.3: `x − x' = ρ1*p1 + ρ2*p2` (ring identity). -/
theorem x_sub_xP :
    xTot q c ρ1 ρ2 p1 p2 x3 - xP q c p1 p2 x3 = ρ1 * p1 + ρ2 * p2 := by
  unfold xTot xP; ring

/-- AL.4: `ρ2 ≤ w + ρ1*p1 + ρ2*p2` (no sign hypotheses needed). -/
theorem rho2_le_w_add :
    ρ2 ≤ wWin ρ1 ρ2 p1 p2 + ρ1 * p1 + ρ2 * p2 := by
  have h := le_max_left (ρ2 * (1 - p2) - ρ1 * p1) 0
  unfold wWin
  nlinarith [h]

/-- Sharpened AL.5 (the AL.6 core): `x' + ℓ + ρ1*p1 ≤ x`. -/
theorem xP_add_l_add_le (hρ1 : 0 ≤ ρ1) (hρ2 : 0 ≤ ρ2)
    (hp1 : 0 ≤ p1) (hp1' : p1 ≤ 1) (hp2 : 0 ≤ p2) :
    xP q c p1 p2 x3 + lWin ρ1 ρ2 p1 p2 + ρ1 * p1
      ≤ xTot q c ρ1 ρ2 p1 p2 x3 := by
  have hid := x_sub_xP (q := q) (c := c) (ρ1 := ρ1) (ρ2 := ρ2)
    (p1 := p1) (p2 := p2) (x3 := x3)
  have h1 : ρ1 * (1 - p1) ≥ 0 := mul_nonneg hρ1 (by linarith)
  have h2 : ρ2 * p2 ≥ 0 := mul_nonneg hρ2 hp2
  rcases max_cases (ρ2 * p2 - ρ1 * (1 - p1)) 0 with ⟨hEq, _⟩ | ⟨hEq, _⟩ <;>
    · unfold lWin
      rw [hEq]
      nlinarith [hid]

/-- AL.5: `x' + ℓ ≤ x`. -/
theorem xP_add_l_le (hρ1 : 0 ≤ ρ1) (hρ2 : 0 ≤ ρ2)
    (hp1 : 0 ≤ p1) (hp1' : p1 ≤ 1) (hp2 : 0 ≤ p2) :
    xP q c p1 p2 x3 + lWin ρ1 ρ2 p1 p2 ≤ xTot q c ρ1 ρ2 p1 p2 x3 := by
  have h := xP_add_l_add_le (q := q) (c := c) (x3 := x3)
    hρ1 hρ2 hp1 hp1' hp2
  nlinarith [mul_nonneg hρ1 hp1]

/-- AL.7a: `ρ1*p1 ≤ x`. -/
theorem rho1p1_le_x (hρ1 : 0 ≤ ρ1) (hρ2 : 0 ≤ ρ2) (hq : 1 ≤ q)
    (hc : 0 < c) (hp1 : 0 ≤ p1) (hp2 : 0 ≤ p2) (hx3 : 0 ≤ x3) :
    ρ1 * p1 ≤ xTot q c ρ1 ρ2 p1 p2 x3 := by
  unfold xTot
  nlinarith [mul_nonneg hρ2 hp2, mul_nonneg (le_of_lt hc) hp2,
    mul_nonneg (mul_nonneg (by linarith : (0:ℚ) ≤ q) (le_of_lt hc)) hp1]

/-- **Theorem SUB (core).** `x' + ℓ > k·c ⟹ x > k·c`. -/
theorem sub_core (hρ1 : 0 ≤ ρ1) (hρ2 : 0 ≤ ρ2)
    (hp1 : 0 ≤ p1) (hp1' : p1 ≤ 1) (hp2 : 0 ≤ p2) {k : ℚ}
    (h : k * c < xP q c p1 p2 x3 + lWin ρ1 ρ2 p1 p2) :
    k * c < xTot q c ρ1 ρ2 p1 p2 x3 :=
  lt_of_lt_of_le h (xP_add_l_le hρ1 hρ2 hp1 hp1' hp2)

/-- SUB.1: one slot ⟹ the `d3 = e3` threshold (`e3 ≤ c`). -/
theorem sub_d3 (hρ1 : 0 ≤ ρ1) (hρ2 : 0 ≤ ρ2)
    (hp1 : 0 ≤ p1) (hp1' : p1 ≤ 1) (hp2 : 0 ≤ p2) (he3c : e3 ≤ c)
    (h : 1 * c < xP q c p1 p2 x3 + lWin ρ1 ρ2 p1 p2) :
    e3 < xTot q c ρ1 ρ2 p1 p2 x3 := by
  have hs := sub_core hρ1 hρ2 hp1 hp1' hp2 h
  linarith

/-- SUB.2: two slots ⟹ the `d2 = c + ρ2` threshold (`ρ2 < c`). -/
theorem sub_d2 (hρ1 : 0 ≤ ρ1) (hρ2 : 0 ≤ ρ2) (hρ2c : ρ2 < c)
    (hp1 : 0 ≤ p1) (hp1' : p1 ≤ 1) (hp2 : 0 ≤ p2)
    (h : 2 * c < xP q c p1 p2 x3 + lWin ρ1 ρ2 p1 p2) :
    c + ρ2 < xTot q c ρ1 ρ2 p1 p2 x3 := by
  have hs := sub_core hρ1 hρ2 hp1 hp1' hp2 h
  linarith

/-- SUB.3: two slots, `m ≥ 2` (`2e3 ≤ c`) ⟹ the `d2+d3` threshold. -/
theorem sub_d2d3_m2 (hρ1 : 0 ≤ ρ1) (hρ2 : 0 ≤ ρ2) (hρ2e3 : ρ2 < e3)
    (h2e3 : 2 * e3 ≤ c)
    (hp1 : 0 ≤ p1) (hp1' : p1 ≤ 1) (hp2 : 0 ≤ p2)
    (h : 2 * c < xP q c p1 p2 x3 + lWin ρ1 ρ2 p1 p2) :
    c + ρ2 + e3 < xTot q c ρ1 ρ2 p1 p2 x3 := by
  have hs := sub_core hρ1 hρ2 hp1 hp1' hp2 h
  linarith

/-- SUB.4: three slots ⟹ the triple threshold, any `m` (`e3 ≤ c`). -/
theorem sub_d2d3_k3 (hρ1 : 0 ≤ ρ1) (hρ2 : 0 ≤ ρ2) (hρ2e3 : ρ2 < e3)
    (he3c : e3 ≤ c)
    (hp1 : 0 ≤ p1) (hp1' : p1 ≤ 1) (hp2 : 0 ≤ p2)
    (h : 3 * c < xP q c p1 p2 x3 + lWin ρ1 ρ2 p1 p2) :
    c + ρ2 + e3 < xTot q c ρ1 ρ2 p1 p2 x3 := by
  have hs := sub_core hρ1 hρ2 hp1 hp1' hp2 h
  linarith

/-- Ceiling bound feeding FINAL-CAP (MANUSCRIPT.md §9): for `c > 0`,
`⌈(x'+ℓ−c)/c⌉ < (x − ρ1·p1)/c`. -/
theorem ceil_lt_key (hρ1 : 0 ≤ ρ1) (hρ2 : 0 ≤ ρ2)
    (hp1 : 0 ≤ p1) (hp1' : p1 ≤ 1) (hp2 : 0 ≤ p2) (hc : 0 < c) :
    ((⌈(xP q c p1 p2 x3 + lWin ρ1 ρ2 p1 p2 - c) / c⌉ : ℚ)
      < (xTot q c ρ1 ρ2 p1 p2 x3 - ρ1 * p1) / c) := by
  have hceil := Int.ceil_lt_add_one
    ((xP q c p1 p2 x3 + lWin ρ1 ρ2 p1 p2 - c) / c)
  have hkey := xP_add_l_add_le (q := q) (c := c) (x3 := x3)
    hρ1 hρ2 hp1 hp1' hp2
  have hdiv : (xP q c p1 p2 x3 + lWin ρ1 ρ2 p1 p2 - c) / c + 1
      = (xP q c p1 p2 x3 + lWin ρ1 ρ2 p1 p2) / c := by
    field_simp
    ring
  have hmono : (xP q c p1 p2 x3 + lWin ρ1 ρ2 p1 p2) / c
      ≤ (xTot q c ρ1 ρ2 p1 p2 x3 - ρ1 * p1) / c := by
    gcongr
    linarith
  calc (⌈(xP q c p1 p2 x3 + lWin ρ1 ρ2 p1 p2 - c) / c⌉ : ℚ)
      < (xP q c p1 p2 x3 + lWin ρ1 ρ2 p1 p2 - c) / c + 1 := hceil
    _ = (xP q c p1 p2 x3 + lWin ρ1 ρ2 p1 p2) / c := hdiv
    _ ≤ (xTot q c ρ1 ρ2 p1 p2 x3 - ρ1 * p1) / c := hmono

/-- AL8(a), forward: `x' < w ⟹ x < ρ2`. -/
theorem ultrathin_fwd (hρ1 : 0 ≤ ρ1)
    (hq : 1 ≤ q) (hc : 0 < c)
    (hp1 : 0 ≤ p1) (hp2 : 0 ≤ p2) (hx3 : 0 ≤ x3)
    (h : xP q c p1 p2 x3 < wWin ρ1 ρ2 p1 p2) :
    xTot q c ρ1 ρ2 p1 p2 x3 < ρ2 := by
  have hxP : 0 ≤ xP q c p1 p2 x3 := by
    unfold xP
    nlinarith [mul_nonneg (mul_nonneg (by linarith : (0:ℚ) ≤ q)
      (le_of_lt hc)) hp1, mul_nonneg (le_of_lt hc) hp2]
  have hid := x_sub_xP (q := q) (c := c) (ρ1 := ρ1) (ρ2 := ρ2)
    (p1 := p1) (p2 := p2) (x3 := x3)
  rcases max_cases (ρ2 * (1 - p2) - ρ1 * p1) 0 with ⟨hEq, _⟩ | ⟨hEq, _⟩
  · unfold wWin at h
    rw [hEq] at h
    nlinarith [h, hid]
  · unfold wWin at h
    rw [hEq] at h
    exact absurd h (not_lt.mpr hxP)

/-- AL8(a), reverse: `x < ρ2 ⟹ x' < w`. Hypotheses encode the open
regime and chain data (`ρ1 < c`, `ρ2 < c`, `1 ≤ q`); the derivation is
MANUSCRIPT.md AL.7 made explicit. -/
theorem ultrathin_rev (hρ1 : 0 ≤ ρ1) (hρ1c : ρ1 < c) (hρ2 : 0 < ρ2)
    (hρ2c : ρ2 < c) (hq : 1 ≤ q) (hc : 0 < c)
    (hp1 : 0 ≤ p1) (hp1' : p1 ≤ 1) (hp2 : 0 ≤ p2) (hp2' : p2 ≤ 1)
    (hx3 : 0 ≤ x3)
    (h : xTot q c ρ1 ρ2 p1 p2 x3 < ρ2) :
    xP q c p1 p2 x3 < wWin ρ1 ρ2 p1 p2 := by
  have hd1 : 0 < q * c + ρ1 := by nlinarith
  have hd2 : 0 < c + ρ2 := by nlinarith
  have hp2x : (c + ρ2) * p2 < ρ2 := by
    unfold xTot at h
    nlinarith [mul_nonneg (mul_nonneg (by linarith : (0:ℚ) ≤ q)
      (le_of_lt hc)) hp1, mul_nonneg hρ1 hp1]
  have hp1x : (q * c + ρ1) * p1 < ρ2 := by
    unfold xTot at h
    nlinarith [mul_nonneg (le_of_lt hd2) hp2]
  -- key product inequality: ρ1·p1·[(c+ρ2)(qc+ρ1)] < ρ2(1−p2)·[(c+ρ2)(qc+ρ1)]
  have hf : 0 < (c + ρ2) * (q * c + ρ1) := mul_pos hd2 hd1
  have key : ρ1 * p1 * ((c + ρ2) * (q * c + ρ1))
      < ρ2 * (1 - p2) * ((c + ρ2) * (q * c + ρ1)) := by
    have hA : ρ1 * p1 * ((c + ρ2) * (q * c + ρ1)) ≤ ρ1 * ρ2 * (c + ρ2) := by
      nlinarith [mul_le_mul_of_nonneg_left (le_of_lt hp1x) hρ1,
        mul_nonneg hρ1 hp1]
    have hB : ρ2 * c * (q * c + ρ1) < ρ2 * (1 - p2) * ((c + ρ2) * (q * c + ρ1)) := by
      have h1 : ρ2 * c < ρ2 * (1 - p2) * (c + ρ2) := by
        nlinarith [mul_lt_mul_of_pos_left hp2x hρ2]
      nlinarith [mul_lt_mul_of_pos_right h1 hd1]
    have hC : ρ1 * ρ2 * (c + ρ2) ≤ ρ2 * c * (q * c + ρ1) := by
      have h1 : ρ1 * ρ2 ≤ c * c := by nlinarith
      have h2 : ρ2 * (ρ1 * ρ2) ≤ ρ2 * (c * c) :=
        mul_le_mul_of_nonneg_left h1 (le_of_lt hρ2)
      have h3 : ρ2 * (c * c) ≤ ρ2 * (q * (c * c)) := by
        have hcc : 0 < c * c := mul_pos hc hc
        have hq1 : 0 ≤ q - 1 := by linarith
        nlinarith [mul_nonneg (mul_nonneg (le_of_lt hρ2) (le_of_lt hcc)) hq1]
      nlinarith [h2, h3]
    linarith
  have hstep : ρ1 * p1 < ρ2 * (1 - p2) := lt_of_mul_lt_mul_right key (le_of_lt hf)
  have hwEq : wWin ρ1 ρ2 p1 p2 = ρ2 * (1 - p2) - ρ1 * p1 :=
    max_eq_left (by linarith)
  rw [hwEq]
  have hid := x_sub_xP (q := q) (c := c) (ρ1 := ρ1) (ρ2 := ρ2)
    (p1 := p1) (p2 := p2) (x3 := x3)
  nlinarith [h, hid]

/-- FINAL-CAP closing arithmetic, `m ≥ 2`, `s ∈ S` case
(MANUSCRIPT.md §9): `k + 1 < k/m` is impossible (`m ≥ 1`, `k ≥ 0`). -/
theorem fc_arith_sin (m k : ℚ) (hm : 1 ≤ m) (hk : 0 ≤ k) :
    ¬ (k + 1 < k / m) := by
  intro h
  have hle : k / m ≤ k := div_le_self hk hm
  linarith

/-- FINAL-CAP closing arithmetic, `m ≥ 2`, `s ∉ S` case:
`k + 1 < (k+2)/m` is impossible (`m ≥ 2`, `k ≥ 0`). -/
theorem fc_arith_sout (m k : ℚ) (hm : 2 ≤ m) (hk : 0 ≤ k) :
    ¬ (k + 1 < (k + 2) / m) := by
  intro h
  have hm0 : 0 < m := by linarith
  rw [lt_div_iff₀ hm0] at h
  nlinarith

end Msverify.Safety

/-
Historical rational one-arc reduction for two demands. See
EstablishedBounds/Aggregate.lean for the real graph theorem and its
proof starting from aggregate flow constraints.
-/
import Mathlib

namespace Msverify.K2

/-- Lemma 1 (k=2 case): floor-chain facts. With `q := ⌊d₁/d₂⌋`:
`1 ≤ q`, `q·d₂ ≤ d₁`, and `d₁ − q·d₂ < d₂`. -/
theorem chain_facts (d1 d2 : ℚ) (h2 : 0 < d2) (h12 : d2 ≤ d1) :
    1 ≤ ⌊d1 / d2⌋ ∧ (⌊d1 / d2⌋ : ℚ) * d2 ≤ d1
      ∧ d1 - (⌊d1 / d2⌋ : ℚ) * d2 < d2 := by
  have hq1 : 1 ≤ ⌊d1 / d2⌋ := by
    rw [Int.le_floor]
    push_cast
    rw [le_div_iff₀ h2]
    linarith
  have hfl : (⌊d1 / d2⌋ : ℚ) ≤ d1 / d2 := Int.floor_le _
  have hfu : d1 / d2 < (⌊d1 / d2⌋ : ℚ) + 1 := Int.lt_floor_add_one _
  refine ⟨hq1, ?_, ?_⟩
  · calc (⌊d1 / d2⌋ : ℚ) * d2 ≤ (d1 / d2) * d2 :=
          mul_le_mul_of_nonneg_right hfl (le_of_lt h2)
      _ = d1 := by field_simp
  · have h := mul_lt_mul_of_pos_right hfu h2
    rw [div_mul_cancel₀ _ (ne_of_gt h2)] at h
    linarith

/-- Lemma 2, per-arc core (two commodities, general chain values):
if the rounded routing is within `e₁` on this arc, the original
demands routed on the same paths are within `e₁ + ρ₁ + ρ₂`. -/
theorem residual_riding_arc (e1 e2 ρ1 ρ2 p1 p2 i1 i2 : ℚ)
    (hρ1 : 0 ≤ ρ1) (hρ2 : 0 ≤ ρ2)
    (hp1 : 0 ≤ p1) (hp1' : p1 ≤ 1) (hp2 : 0 ≤ p2) (hp2' : p2 ≤ 1)
    (hi1 : i1 = 0 ∨ i1 = 1) (hi2 : i2 = 0 ∨ i2 = 1)
    (hMS : |e1 * i1 + e2 * i2 - (e1 * p1 + e2 * p2)| ≤ e1) :
    |(e1 + ρ1) * i1 + (e2 + ρ2) * i2
      - ((e1 + ρ1) * p1 + (e2 + ρ2) * p2)| ≤ e1 + ρ1 + ρ2 := by
  have h1 := abs_le.mp hMS
  have b1 : ρ1 * p1 ≥ 0 := mul_nonneg hρ1 hp1
  have b2 : ρ2 * p2 ≥ 0 := mul_nonneg hρ2 hp2
  have b3 : ρ1 * (1 - p1) ≥ 0 := mul_nonneg hρ1 (by linarith)
  have b4 : ρ2 * (1 - p2) ≥ 0 := mul_nonneg hρ2 (by linarith)
  rcases hi1 with h | h <;> rcases hi2 with h' | h' <;> subst h <;> subst h' <;>
    (rw [abs_le]; constructor <;> nlinarith [h1.1, h1.2])

/-- **Theorem A, per-arc** (Conjecture 1 for k = 2, reduction form).
Hypothesis `hMS` is the per-arc content of Theorem MS4 applied to the
rounded chain `(e₁, d₂) = (⌊d₁/d₂⌋·d₂, d₂)`; conclusion: the original
routing is within `d₁ = d_max` on this arc. -/
theorem k2_arc (d1 d2 p1 p2 i1 i2 : ℚ) (h2 : 0 < d2) (h12 : d2 ≤ d1)
    (hp1 : 0 ≤ p1) (hp1' : p1 ≤ 1) (hp2 : 0 ≤ p2) (hp2' : p2 ≤ 1)
    (hi1 : i1 = 0 ∨ i1 = 1) (hi2 : i2 = 0 ∨ i2 = 1)
    (hMS : |(⌊d1 / d2⌋ : ℚ) * d2 * i1 + d2 * i2
      - ((⌊d1 / d2⌋ : ℚ) * d2 * p1 + d2 * p2)| ≤ (⌊d1 / d2⌋ : ℚ) * d2) :
    |d1 * i1 + d2 * i2 - (d1 * p1 + d2 * p2)| ≤ d1 := by
  obtain ⟨hq1, he1, hρ1⟩ := chain_facts d1 d2 h2 h12
  have h := residual_riding_arc ((⌊d1 / d2⌋ : ℚ) * d2) d2
    (d1 - (⌊d1 / d2⌋ : ℚ) * d2) 0 p1 p2 i1 i2
    (by linarith) le_rfl hp1 hp1' hp2 hp2' hi1 hi2 hMS
  have heq : (⌊d1 / d2⌋ : ℚ) * d2 + (d1 - (⌊d1 / d2⌋ : ℚ) * d2) = d1 := by
    ring
  rw [heq, add_zero] at h
  convert h using 2 <;> ring

end Msverify.K2

import Covering.SparseCost
import Covering.Precision

/-! Relative error in the range accessible to a pair. -/
noncomputable section
open Real
namespace Cube.Compress
variable {n q d l r t v : ℕ} {Y : ℝ}

lemma root_loss (hr : 64 ≤ r) (hd : r ≤ d) (hy : (r:ℝ)^2*Y ≤ t) :
    (√(t:ℝ)+√Y)^2 + 53*t/(d:ℝ)^2 ≤ (1+4*err r)*t := by
  have rp : (0:ℝ) < r := Nat.cast_pos.mpr (by omega)
  have dp : (0:ℝ) < d := Nat.cast_pos.mpr (by omega)
  have ep := err_pos hr
  have he := err_low hr
  have h : √Y ≤ err r * √(t:ℝ) := by
    rw [sqrt_le_left (by positivity),mul_pow,sq_sqrt (Nat.cast_nonneg _),err]
    field_simp
    linarith
  have s : 53*(t:ℝ)/d^2 ≤ err r*t := by
    have h' : (53:ℝ)*r ≤ d^2 := by exact_mod_cast (show 53*r ≤ d^2 by nlinarith)
    rw [err]
    field_simp
    linarith [mul_le_mul_of_nonneg_right h' (Nat.cast_nonneg t)]
  apply (add_le_add (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl h) 2) s).trans
  rw [← one_add_mul,mul_pow,sq_sqrt (Nat.cast_nonneg _),← add_mul]
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  nlinarith [mul_le_mul_of_nonneg_right he ep.le]

variable [NeZero q]

lemma fee_le (hd : l ≤ d) {p : ℝ} :
    fee q n d l t ≤ p*t ↔ density q n d l t ≤ p*frac q d l t := by
  have hp : (0:ℝ) < number q d l := Nat.cast_pos.mpr (number_pos hd)
  rw [fee,frac,← mul_div_assoc,le_div_iff₀ hp,mul_comm]

theorem below_cap (hr : 64 ≤ r) (hq : 2 ≤ q) (hl : 2 ≤ l) (hd : l < d) (hn : d ≤ n)
    (hrd : r ≤ d) (ht : 0 < t) (hu : t ≤ number q (d-2) (l-2))
    (h : (r:ℝ)^2*loss q d (d-l) ≤ t) :
    density q n d l t ≤ (1+4*err r)*frac q d l t :=
  (fee_le hd.le).mp ((sparse hq hl hd hn ht hu).trans (root_loss hr hrd h))

end Cube.Compress

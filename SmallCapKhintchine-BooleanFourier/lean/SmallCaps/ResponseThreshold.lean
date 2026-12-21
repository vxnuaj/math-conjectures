import SmallCaps.Response
import Mathlib.Analysis.Real.Pi.Bounds

noncomputable section
namespace SmallCaps
open Real

theorem density_at_shift : 1/38300 ≤ φ (263/60) := by
  have h : exp ((263/60)^2/2) ≤ 15200 := by
    apply le_of_pow_le_pow_left₀ (n := 8) (by norm_num) (by norm_num)
    rw [← exp_nat_mul]
    apply le_trans (b := exp ((77:ℕ)*1))
    · exact exp_le_exp.mpr (by norm_num)
    rw [exp_nat_mul]
    exact (pow_le_pow_left₀ (exp_pos _).le exp_one_lt_d9.le 77).trans (by norm_num)
  have hp : √(2*π) ≤ 251/100 := by
    apply (sqrt_le_iff.mpr ⟨by norm_num,?_⟩)
    linarith only [pi_lt_d2]
  rw [φ,neg_div,exp_neg,← one_div,← div_mul_eq_div_div,div_le_div_iff₀
    (by norm_num) (by positivity)]
  linarith only [mul_le_mul h hp (sqrt_nonneg _) (by norm_num)]

theorem response_at_shift : 1/91000 ≤ 1-response (263/60) := by
  apply le_trans _ (mills_lower _ (by norm_num))
  unfold millsTest
  linarith only [density_at_shift]

end SmallCaps

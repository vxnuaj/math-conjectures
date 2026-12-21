import RepairPath
noncomputable section
open Finset Real
namespace Mass.Repair
variable {J I : Type} [Fintype J] [Fintype I]

variable {p s ε a b t : ℝ}

theorem noIncrease (hp : 0 < p) (hs : 0 < s) (he : 0 < ε)
    (ab : a + ε/p ≤ b - ε/s) (t : ℝ) :
    p * |a+ε/p-t| + s * |b-ε/s-t| ≤ p * |a-t| + s * |b-t| := by
  have pp : p*(ε/p) = ε := mul_div_cancel₀ _ hp.ne'
  have ss : s*(ε/s) = ε := mul_div_cancel₀ _ hs.ne'
  have l := mul_le_mul_of_nonneg_left (le_abs_self (a-t)) hp.le
  have r := mul_le_mul_of_nonneg_left (le_abs_self (b-t)) hs.le
  have l' := mul_le_mul_of_nonneg_left (neg_le_abs (a-t)) hp.le
  have r' := mul_le_mul_of_nonneg_left (neg_le_abs (b-t)) hs.le
  rcases le_total t (a+ε/p) with left|left
  · rw [abs_of_nonneg (sub_nonneg.mpr left),abs_of_nonneg (sub_nonneg.mpr (left.trans ab))]
    linarith only [pp,ss,l,r]
  rw [abs_of_nonpos (sub_nonpos.mpr left)]
  rcases le_total t (b-ε/s) with right|right
  · rw [abs_of_nonneg (sub_nonneg.mpr right)]
    linarith only [pp,ss,l',r,he]
  rw [abs_of_nonpos (sub_nonpos.mpr right)]
  linarith only [pp,ss,l',r']

theorem decrease (hp : 0 < p) (hs : 0 < s)
    (ha : t ≤ a-ε/p) (hb : b+ε/s ≤ t) :
    p * |a-ε/p-t| + s * |b+ε/s-t| + 2*ε ≤ p * |a-t| + s * |b-t| := by
  rw [abs_of_nonneg (sub_nonneg.mpr ha),abs_of_nonpos (sub_nonpos.mpr hb)]
  linarith only [mul_div_cancel₀ ε hp.ne',mul_div_cancel₀ ε hs.ne',
    mul_le_mul_of_nonneg_left (le_abs_self (a-t)) hp.le,
    mul_le_mul_of_nonneg_left (neg_le_abs (b-t)) hs.le]
end Mass.Repair

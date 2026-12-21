import SmallCaps.Gaussian

noncomputable section
namespace SmallCaps
open Real Filter MeasureTheory Set

theorem gaussian_sign {b : ℝ} (hb : 0 ≤ b) :
    gaussian (fun z => sg (b-z)) = response b := by
  have he : (fun z => sg (b-z) * φ z) = fun z => φ z - 2*(Ioi b).indicator φ z := by
    funext z
    by_cases hz : b < z
    · rw [indicator_of_mem (mem_Ioi.mpr hz),sg,if_neg (not_le.mpr (sub_neg.mpr hz))]
      ring
    rw [indicator_of_notMem (mt mem_Ioi.mp hz),sg,if_pos (sub_nonneg.mpr (le_of_not_gt hz))]
    ring
  rw [gaussian,he,integral_sub φ_integrable ((φ_integrable.indicator measurableSet_Ioi).const_mul _),
    integral_const_mul,integral_indicator measurableSet_Ioi,φ_mass,φ_tail hb]
  ring

theorem gaussian_slope {t : ℝ} (ht : 0 ≤ t) (w : ℝ) :
    gaussian (fun z => w*sg (t*w+z)) = |w| * response (t*|w|) := by
  rw [← gaussian_sign (mul_nonneg ht (abs_nonneg w))]
  unfold gaussian
  simp only [mul_assoc,integral_const_mul]
  rcases le_total 0 w with hw|hw
  · rw [abs_of_nonneg hw,← integral_neg_eq_self]
    simp [φ,sub_eq_add_neg]
  rw [abs_of_nonpos hw,neg_mul,← mul_neg,← integral_neg]
  congr 1
  have ha : ∀ᵐ z : ℝ, z ≠ -(t*w) := by
    rw [ae_iff]
    simp
  apply integral_congr_ae
  filter_upwards [ha] with z hz
  unfold sg
  rcases lt_or_gt_of_ne hz with hl|hl
  · rw [if_neg (by linarith),if_pos (by linarith)]
    ring
  rw [if_pos (by linarith),if_neg (by linarith)]
  ring

theorem slope_sign_iff (m : ℕ) (θ t : ℝ) :
    slope m θ t ↔ 0 < t ∧
      E (fun x : Cube m => gaussian (fun z => walk x * sg (t * walk x + z))) = m*θ := by
  unfold slope
  by_cases ht : 0 < t
  · simp only [gaussian_slope ht.le,corr]
  simp [ht]

end SmallCaps

import Covering.Normal
import Covering.Smoothing

/-! Fixed quantiles of sums, including bounded or vanishing variance.
The soft upper estimate has an additive loss independent of dimension. -/
open Real
noncomputable section
namespace Covers.Gauss
open Law

def η (z : ℝ) := min (Φ z) (min (1-Φ z) (φ (|z|+1)))
def B (z : ℝ) := (errorConst + 2/Z + 10) / η z
def C (z : ℝ) := (|z|+1+8/η z) * B z

lemma η_pos (z : ℝ) : 0 < η z :=
  lt_min (mem z).1 (lt_min (by linarith [(mem z).2]) (pos _))

lemma η_le (z : ℝ) : η z ≤ Φ z ∧ η z ≤ 1-Φ z :=
  ⟨min_le_left .., (min_le_right ..).trans (min_le_left ..)⟩

lemma η_le_one (z : ℝ) : η z ≤ 1 := (η_le z).1.trans (mem _).2.le

lemma B_eq (z : ℝ) : η z * B z = errorConst + 2/Z + 10 := by
  unfold B
  exact mul_div_cancel₀ _ (η_pos _).ne'

lemma B_ge (z : ℝ) : 1 ≤ B z := by
  apply le_of_mul_le_mul_left _ (η_pos z)
  rw [B_eq, mul_one]
  linarith [η_le_one z, err_pos, div_pos (by norm_num : (0:ℝ)<2) Z_pos]

lemma C_ge (z : ℝ) : B z ≤ C z := by
  have hp := η_pos z
  exact le_mul_of_one_le_left (zero_le_one.trans (B_ge z))
    (by linarith [abs_nonneg z, show 0 ≤ 8 / η z by positivity])

lemma C_pos (z : ℝ) : 0 < C z := zero_lt_one.trans_le ((B_ge z).trans (C_ge z))

lemma increment {z x y : ℝ} (hx : z-1 ≤ x) (hy : y ≤ z+1) (h : x ≤ y) :
    η z * (y-x) ≤ Φ y - Φ x := by
  rcases h.eq_or_lt with rfl|h
  · simp
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope Φ φ h continuous.continuousOn
    (fun t _ => deriv_Φ t)
  rw [← le_div_iff₀ (sub_pos.mpr h), ← he]
  apply ((min_le_right ..).trans (min_le_right ..) : η z ≤ φ (|z|+1)).trans
  unfold φ kernel
  apply div_le_div_of_nonneg_right _ Z_pos.le
  rw [exp_le_exp]
  have hu : |t| ≤ |z|+1 := by
    rw [abs_le]
    constructor <;> linarith [ht.1,ht.2, le_abs_self z,neg_le_abs z]
  nlinarith [sq_abs t, abs_nonneg t]

variable {X : Type} [Fintype X] (P : Law X) (g : X → ℝ)

lemma soft_approx {s M μ : ℝ} (hs : 0 < s)
    (h : ∀ a, |P.cdf g a - Φ ((a-μ)/s)| ≤ errorConst*M/s) (a : ℝ) :
    P.soft g a ≤ Φ ((a-μ)/s) + errorConst*M/s + 2*(1/Z / s) := by
  have hp := Z_pos
  apply P.smoothing g (fun t => Φ ((t-μ)/s) + errorConst*M/s) (K := 1/Z/s) (by positivity)
  · intro t
    linarith [(abs_le.mp (h t)).2]
  intro t
  have hh := (abs_le.mp (lipschitz ((t+1-μ)/s) ((t-μ)/s))).2
  rw [← sub_div, show t+1-μ-(t-μ) = 1 by ring, abs_of_pos (by positivity : 0 < 1/s),
    ← mul_div_assoc, mul_one] at hh
  linarith

private lemma large {s M μ e : ℝ} (hm : 1 ≤ M) (z : ℝ)
    (hs : B z * M ≤ s) (he : e*s ≤ M)
    (hn : ∀ a, |P.cdf g a - Φ ((a-μ)/s)| ≤ errorConst*M/s) :
    P.soft g (μ+z*s-C z*M) < Φ z ∧ Φ z + 7*e < P.cdf g (μ+z*s+C z*M) := by
  have hp := zero_lt_one.trans_le hm
  have hb := zero_lt_one.trans_le (B_ge z)
  have hs' := (mul_pos hb hp).trans_le hs
  have hu : 0 ≤ B z*M/s := by positivity
  have hu' : B z*M/s ≤ 1 := (div_le_one hs').mpr hs
  have hb' : η z * (B z*M/s) = (errorConst+2/Z+10)*M/s := by
    rw [← mul_div_assoc, ← mul_assoc, B_eq]
  have sumEq : (errorConst+2/Z+10)*M/s = errorConst*M/s+(2/Z)*M/s+10*(M/s) := by ring
  have hC := mul_le_mul_of_nonneg_right (C_ge z) hp.le
  have he' : e ≤ M/s := (le_div_iff₀ hs').mpr he
  have hh : 2*(1/Z/s) ≤ (2/Z)*M/s := by
    rw [← mul_div_assoc, ← mul_div_assoc, mul_one]
    exact div_le_div_of_nonneg_right
      (le_mul_of_one_le_right (div_nonneg (by norm_num) Z_pos.le) hm) hs'.le
  constructor
  · apply lt_of_le_of_lt (P.soft_mono g (show μ+z*s-C z*M ≤ μ+z*s-B z*M by linarith))
    have h := soft_approx P g hs' hn (μ+z*s-B z*M)
    rw [show (μ+z*s-B z*M-μ)/s = z-B z*M/s by field_simp; ring] at h
    have hi := increment (z := z) (x := z-B z*M/s) (y := z)
      (by linarith) (by linarith) (by linarith)
    rw [sub_sub_cancel, hb', sumEq] at hi
    linarith [div_pos hp hs']
  apply lt_of_lt_of_le _ (P.cdf_mono g (show μ+z*s+B z*M ≤ μ+z*s+C z*M by linarith))
  have h := (abs_le.mp (hn (μ+z*s+B z*M))).1
  rw [show (μ+z*s+B z*M-μ)/s = z+B z*M/s by field_simp; ring] at h
  have hi := increment (z := z) (x := z) (y := z+B z*M/s)
    (by linarith) (by linarith) (by linarith)
  rw [add_sub_cancel_left, hb', sumEq] at hi
  have he'' : 0 ≤ 2/Z * M / s := div_nonneg
    (mul_nonneg (div_nonneg (by norm_num) Z_pos.le) hp.le) hs'.le
  linarith [div_pos hp hs']

private lemma small {s M μ e : ℝ} (hm : 1 ≤ M) (z : ℝ) (hs : 0 ≤ s) (hs' : s ≤ B z * M)
    (he : 28*e ≤ η z) (hv : P.avg (fun x => (g x-μ)^2) = s^2) :
    P.soft g (μ+z*s-C z*M) < Φ z ∧ Φ z + 7*e < P.cdf g (μ+z*s+C z*M) := by
  let r := 4 * (B z*M) / η z
  have hp := η_pos z
  have hp' := η_le_one z
  have h₁ := (η_le z).1
  have h₂ := (η_le z).2
  have hB : 1 ≤ B z*M := one_le_mul_of_one_le_of_one_le (B_ge z) hm
  have hB' := zero_lt_one.trans_le hB
  have hr : 0 < r := by dsimp [r]; positivity
  have eq : r * η z = 4 * (B z*M) := div_mul_cancel₀ _ hp.ne'
  have hC : |z*s| + 2*r ≤ C z*M := by
    rw [abs_mul,abs_of_nonneg hs,C]
    have hs'' := mul_le_mul_of_nonneg_left hs' (abs_nonneg z)
    have hh : 8/η z * B z * M = 2*r := by unfold r; ring
    linarith
  have expb : exp (-r) ≤ η z / 4 := by
    rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
    have h := mul_le_mul_of_nonneg_right (add_one_le_exp r) (by positivity : 0 ≤ η z/4)
    nlinarith
  have varb : s^2/r^2 ≤ η z/4 := by
    rw [← div_pow]
    have h : s/r ≤ η z/4 := by rw [div_le_iff₀ hr]; linarith
    have : 0 ≤ s/r := by positivity
    nlinarith
  obtain ⟨hl,hu⟩ := P.cdf_tails g hr hv
  constructor
  · have h : μ+z*s-C z*M+r ≤ μ-r := by linarith [le_abs_self (z*s)]
    have hg := (P.cdf_mono g h).trans hl
    linarith [(P.soft_bounds g (μ+z*s-C z*M) r).2]
  have h : μ+r ≤ μ+z*s+C z*M := by linarith [neg_le_abs (z*s)]
  exact lt_of_lt_of_le (by linarith : Φ z + 7*e < P.cdf g (μ+r)) (P.cdf_mono g h)

theorem quantiles {s M μ e : ℝ} (hm : 1 ≤ M) (z : ℝ) (hs : 0 ≤ s)
    (he : 28*e ≤ η z) (he' : e*s ≤ M) (hv : P.avg (fun x => (g x-μ)^2) = s^2)
    (hn : 0 < s → ∀ a, |P.cdf g a - Φ ((a-μ)/s)| ≤ errorConst*M/s) :
    P.soft g (μ+z*s-C z*M) < Φ z ∧ Φ z + 7*e < P.cdf g (μ+z*s+C z*M) := by
  rcases le_total s (B z*M) with h|h
  · exact small P g hm z hs h he hv
  exact large P g hm z h he' (hn (zero_lt_one.trans_le
    ((one_le_mul_of_one_le_of_one_le (B_ge z) hm).trans h)))

end Covers.Gauss

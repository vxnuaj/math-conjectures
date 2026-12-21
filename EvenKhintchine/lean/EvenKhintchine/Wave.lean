import EvenKhintchine.Reduction
import EvenKhintchine.Scale
noncomputable section
namespace EK
open MeasureTheory Real
variable {s p : ℝ} {μ : Measure ℝ}

private theorem cos_rest (u : ℝ) : 0 ≤ cos u - 1 + u^2/2 := by
  rcases lt_trichotomy u 0 with h|h|h
  · simpa [remCos] using (rem_pos (neg_pos.mpr h)).le
  · simp [h]
  · simpa [remCos] using (rem_pos h).le

private theorem power_upper (hs : 1 ≤ s) {c : ℝ} (hc : |c| ≤ 1) :
    |c| ^ s ≤ 1-s*(1-c)+s^2*(1-c)^2 := by
  have hs' : 0 ≤ s := by linarith
  rcases le_or_gt c 0 with h|h
  · apply le_trans (rpow_le_one (abs_nonneg _) hc hs')
    have h1 : 1 ≤ s*(1-c) := one_le_mul_of_one_le_of_one_le hs (by linarith)
    rw [← mul_pow]
    nlinarith
  rw [abs_of_pos h] at hc ⊢
  have hh := one_add_mul_self_le_rpow_one_add (show -1 ≤ c⁻¹ - 1 by
    linarith [inv_pos.mpr h]) hs
  rw [add_sub_cancel,inv_rpow h.le] at hh
  have hlin : 1-c ≤ c⁻¹-1 := by
    field_simp
    nlinarith [sq_nonneg (1-c)]
  have hb : 1+s*(1-c) ≤ (c^s)⁻¹ := by
    linarith [mul_le_mul_of_nonneg_left hlin hs']
  have ht : 0 ≤ s*(1-c) := mul_nonneg hs' (by linarith)
  apply le_trans ((le_inv_comm₀ (by linarith : 0 < 1+s*(1-c)) (rpow_pos_of_pos h s)).mp hb)
  rw [inv_le_iff_one_le_mul₀ (by linarith : 0 < 1+s*(1-c))]
  linarith only [pow_nonneg ht 3]

def waveRem (s x : ℝ) := wave s x ^ 2 - 1 + x^2/2
private lemma waveRem_bounds (hs : 1 ≤ s) (x : ℝ) :
    0 ≤ waveRem s x ∧ waveRem s x ≤
      s * remCos (1 / √s) x + (s^2/2) * remCos (2 / √s) x := by
  let u := x / √s
  have hs' : 0 ≤ s := by linarith
  have hu : x^2 = s*u^2 := by
    unfold u
    rw [div_pow,sq_sqrt hs']
    field_simp
  have he : waveRem s x = |cos u|^s - 1 + s*u^2/2 := by
    unfold waveRem wave
    rw [← rpow_mul_natCast (abs_nonneg _),show s/2 * (↑(2:ℕ):ℝ) = s by push_cast;ring,hu]
  rw [he]
  constructor
  · have hl := one_add_mul_self_le_rpow_one_add (show -1 ≤ |cos u|-1 by
      linarith [abs_nonneg (cos u)]) hs
    rw [add_sub_cancel] at hl
    linarith only [hl, mul_le_mul_of_nonneg_left (le_abs_self (cos u)) hs',
      mul_nonneg hs' (cos_rest u)]
  · have hu' : 2*(1-cos u)^2 ≤ cos (2*u) - 1 + (2*u)^2/2 := by
      rw [cos_two_mul]
      linarith [cos_rest u]
    unfold remCos
    rw [show 1 / √s * x = u by unfold u; ring,
        show 2 / √s * x = 2*u by unfold u; ring]
    linarith only [power_upper hs (abs_cos_le_one u),mul_le_mul_of_nonneg_left hu' (sq_nonneg s)]

theorem wave_int (law : ScaleLaw p μ) (hs : 1 ≤ s) : Integrable (waveRem s) μ := by
  apply ((law.int (1 / √s)).const_mul s |>.add
    ((law.int (2 / √s)).const_mul (s^2/2))).mono'
  · have hm : Measurable (waveRem s) := by unfold waveRem wave; fun_prop
    exact hm.aestronglyMeasurable
  · apply Filter.Eventually.of_forall
    intro x
    rw [Real.norm_eq_abs,abs_of_nonneg (waveRem_bounds hs x).1]
    exact (waveRem_bounds hs x).2

theorem wave_distance (law : ScaleLaw p μ) {t : ℝ} (hs : 1 ≤ s) (ht : 1 ≤ t) :
    Integrable (fun x => (wave s x - wave t x)^2) μ := by
  apply ((wave_int law hs).sub (wave_int law ht)).abs.mono'
  · have hm : Measurable (fun x => (wave s x - wave t x)^2) := by unfold wave; fun_prop
    exact hm.aestronglyMeasurable
  · apply Filter.Eventually.of_forall
    intro x
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    have ha : 0 ≤ wave s x := Real.rpow_nonneg (abs_nonneg _) _
    have hb : 0 ≤ wave t x := Real.rpow_nonneg (abs_nonneg _) _
    change _ ≤ |waveRem s x - waveRem t x|
    unfold waveRem
    rcases le_total (wave t x) (wave s x) with h|h
    · apply le_trans _ (le_abs_self _)
      linarith [mul_le_mul_of_nonneg_left h hb]
    · apply le_trans _ (neg_le_abs _)
      linarith [mul_le_mul_of_nonneg_left h ha]

theorem gap_int (law : ScaleLaw p μ) {n : ℕ} (hn : 1 ≤ n) (hs : 1 ≤ s) :
    Integrable (gap n s) μ := by
  have h : (n:ℝ) ≥ 1 := by exact_mod_cast hn
  have he : gap n s = waveRem n - waveRem s := by ext x; simp [gap,waveRem]
  rw [he]
  exact (wave_int law h).sub (wave_int law hs)
end EK

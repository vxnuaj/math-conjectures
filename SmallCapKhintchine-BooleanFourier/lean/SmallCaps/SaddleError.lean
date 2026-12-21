import SmallCaps.SaddleAverage
import SmallCaps.SaddleMoments
import SmallCaps.SaddleProduct

noncomputable section
namespace SmallCaps.Tilt
open Real Finset MeasureTheory
variable {n : ℕ} {a : Vec n} {t v x b r z : ℝ}


/-! Isolate the price for replacing the complex weight by its modulus.
The first estimate is sufficient unless the lost variance is small. -/

def phasePrice (a : Vec n) (t v : ℝ) :=
    exp (-deficit a t) * (adjusted t v * psi a t v).re -
    (adjusted t v).re * bell v - (modProduct a t v - modBell t v)

theorem price_basic (ht : 0 < t) (a : Vec n) (v : ℝ) :
    phasePrice a t v ≤ 2*v^6/(9*t^6)*bell v := by
  have h := Complex.re_le_norm (adjusted t v * psi a t v)
  rw [norm_mul,adjusted_norm] at h
  unfold phasePrice modProduct modBell
  linarith only [mul_le_mul_of_nonneg_left h (exp_pos (-deficit a t)).le,
    mul_le_mul_of_nonneg_right (adjusted_gap ht v) (bell_pos v).le]

theorem price_far (ht : 24/5 ≤ t) (v : ℝ)
    (h : 1/50 ≤ lost a t ∨ t^2/6 ≤ lost a t*v^2) :
    phasePrice a t v ≤ lost a t * bill v := by
  have ht₀ : 0 < t := by linarith only [ht]
  have hr := lost_nonneg a t
  have ht₆ : (23:ℝ)^3 ≤ t^6 := by
    simpa only [← pow_mul] using pow_le_pow_left₀ (by norm_num) (floor_sq ht) 3
  apply (price_basic ht₀ _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (bill_tail v) hr)
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (bell_pos v).le
  apply (div_le_div_of_nonneg_left (by positivity) (by norm_num : (0:ℝ) < 9*23^3)
    (mul_le_mul_of_nonneg_left ht₆ (by norm_num : (0:ℝ) ≤ 9))).trans
  rcases h with h|h
  · linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ v^6 by positivity),
      show 0 ≤ lost a t*v^8 by positivity,show 0 ≤ v^6 by positivity]
  have he : 23/6 ≤ lost a t*v^2 := by linarith only [floor_sq ht,h]
  linarith only [mul_le_mul_of_nonneg_right he (show 0 ≤ v^6 by positivity),
    show 0 ≤ lost a t*v^6 by positivity,show 0 ≤ v^6 by positivity]

theorem price_fine (ha : normSq a = 1) (ht : 0 < t) (v : ℝ) :
    phasePrice a t v ≤ 2*v^6/(9*t^6) * (t^2 * lost a t) * bell v +
      2*|v|^3/(3*t^3)*‖psi a t v - (bell v:ℂ)‖ := by
  have hd := (deficit_pos ha ht).le
  have he : exp (-deficit a t) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr hd)
  have h₁ : 1 - exp (-deficit a t) ≤ t^2 * lost a t := by
    linarith only [Real.add_one_le_exp (-deficit a t),deficit_le_drift a t,drift_le_lost a t]
  have h₂ := mul_le_mul (adjusted_gap ht v) h₁ (sub_nonneg.mpr he)
    (by positivity : 0 ≤ 2*v^6/(9*t^6))
  let e := (adjusted t v - (‖weight t v‖:ℂ)) * (psi a t v - (bell v:ℂ))
  have h₃ : exp (-deficit a t)*e.re ≤ 2*|v|^3/(3*t^3)*‖psi a t v - (bell v:ℂ)‖ := by
    have h := mul_le_mul_of_nonneg_left (Complex.re_le_norm e) (exp_pos (-deficit a t)).le
    apply (h.trans (mul_le_of_le_one_left (norm_nonneg _) he)).trans
    unfold e
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (adjusted_diff ht v) (norm_nonneg _)
  have h₄ := mul_le_mul_of_nonneg_left (Complex.re_le_norm (psi a t v))
    (mul_nonneg (exp_pos (-deficit a t)).le (norm_nonneg (weight t v)))
  have hh : e.re = (adjusted t v * psi a t v).re - (adjusted t v).re*bell v -
      ‖weight t v‖*((psi a t v).re-bell v) := by
    unfold e
    simp only [Complex.mul_re,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im]
    ring
  rw [hh] at h₃
  unfold phasePrice modProduct modBell
  linarith only [h₃,h₄,mul_le_mul_of_nonneg_right h₂ (bell_pos v).le]

theorem normal_cost (ht : 24/5 ≤ t) (v : ℝ) :
    2*v^6/(9*t^6)*t^2 + 2*|v|^3/(3*t^3)*(t*|v|) ≤
       3/100*v^4+v^6/1000+v^8/100000 := by
  have h₁ : (23:ℝ)^2 ≤ t^4 := by
    simpa only [← pow_mul] using pow_le_pow_left₀ (by norm_num) (floor_sq ht) 2
  have ht₀ : 0 < t := by linarith only [ht]
  have he : 2*v^6/(9*t^6)*t^2 = 2*v^6/(9*t^4) := by field_simp
  have he' : 2*|v|^3/(3*t^3)*(t*|v|) = 2*v^4/(3*t^2) := by
    field_simp
    rw [show |v|^4 = v^4 by rw [show (4:ℕ)=2*2 by decide,pow_mul,sq_abs,pow_mul]]
  rw [he,he']
  apply le_trans (b := 2*v^6/(9*23^2) + 2*v^4/(3*23))
  · have h₂ := floor_sq ht
    gcongr
  rw [← sub_nonneg]
  ring_nf
  positivity

theorem phase_bound (ha : normSq a = 1) (ht : 24/5 ≤ t) (v : ℝ) :
    phasePrice a t v ≤ lost a t*bill v := by
  have hr := lost_nonneg a t
  have hg := (bell_pos v).le
  have ht₀ : 0 < t := by linarith only [ht]
  rcases le_total (1/50) (lost a t) with h|h
  · exact price_far ht _ (.inl h)
  rcases le_total (t^2/6) (lost a t*v^2) with hv|hv
  · exact price_far ht _ (.inr hv)
  have h' := mul_le_mul_of_nonneg_right (bill_center ht v)
    (mul_nonneg hr (exp_pos (-(2/5)*v^2)).le)
  have h'' := mul_le_mul_of_nonneg_right (normal_cost ht v) (mul_nonneg hr hg)
  have hw := mul_le_mul_of_nonneg_left (saddle_product ha ht h hv)
    (by positivity : 0 ≤ 2*|v|^3/(3*t^3))
  rw [bill_eq]
  linarith only [h',h'',hw,price_fine ha ht₀ v]

end SmallCaps.Tilt

import SmallCaps.SaddlePhase

noncomputable section
namespace SmallCaps.Tilt
open Real Finset MeasureTheory
variable {n : ℕ} {a : Vec n} {t v x b r z : ℝ}

/-! One integrable envelope for the phase error, in Gaussian units. -/

def blend (b p q r v : ℝ) := p * gm 4 b v + q * gm 6 b v + r * gm 8 b v
def bill (v : ℝ) :=
  blend (2/5) (1/216) (1/700) (1/15000) v + blend (1/2) (3/100) (1/1000) (1/100000) v

theorem blend_int (hb : 0 < b) (p q r : ℝ) : Integrable (blend b p q r) :=
  (((gm_integrable hb 4).const_mul p).add ((gm_integrable hb 6).const_mul q)).add
    ((gm_integrable hb 8).const_mul r)

theorem blend_integral (hb : 0 < b) (p q r : ℝ) :
    (∫ v, blend b p q r v) = p*(∫ v, gm 4 b v)+q*(∫ v, gm 6 b v)+r*(∫ v, gm 8 b v) := by
  have h₁ := (gm_integrable hb 4).const_mul p
  have h₂ := (gm_integrable hb 6).const_mul q
  have h₃ := (gm_integrable hb 8).const_mul r
  unfold blend
  have hh : Integrable (fun x => p * gm 4 b x + q * gm 6 b x) := h₁.add h₂
  rw [integral_add hh h₃,integral_add h₁ h₂]
  simp_rw [integral_const_mul]

theorem bill_nonneg (v : ℝ) : 0 ≤ bill v := by unfold bill blend gm; positivity

theorem bill_int : Integrable bill :=
  (blend_int (by norm_num : (0:ℝ)<2/5) _ _ _).add
    (blend_int (by norm_num : (0:ℝ)<1/2) _ _ _)

theorem gm_half (n : ℕ) : (∫ v, gm (n+2) (1/2) v) = (n+1)*(∫ v, gm n (1/2) v) := by
  simpa using gm_recur (by norm_num : (0:ℝ)<1/2) n

theorem gm_half_zero : (∫ v, gm 0 (1/2) v) = mass0 := by
  rw [gm_zero,show π/(1/2) = 2*π by ring,mass0]

theorem gm_two_fifths_zero : (∫ v, gm 0 (2/5) v) ≤ 9/8*mass0 := by
  rw [gm_zero]
  have h := mass0_pos
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mass0_sq,sq_sqrt (by positivity)]
  linarith only [pi_pos]

theorem bill_integral : (∫ v, bill v) ≤ 1/5 * mass0 := by
  have h₁ : (0:ℝ) < 2/5 := by norm_num
  have h₂ : (0:ℝ) < 1/2 := by norm_num
  unfold bill
  rw [integral_add (blend_int h₁ _ _ _) (blend_int h₂ _ _ _),
    blend_integral h₁,blend_integral h₂]
  have h (n : ℕ) := gm_recur h₁ n
  have h0 := h 0
  have h2 := h 2
  have h4 := h 4
  have h6 := h 6
  have g0 := gm_half 0
  have g2 := gm_half 2
  have g4 := gm_half 4
  have g6 := gm_half 6
  norm_num at h0 h2 h4 h6 g0 g2 g4 g6
  linarith only [h0,h2,h4,h6,g0,g2,g4,g6,gm_two_fifths_zero,gm_half_zero,mass0_pos]

theorem bill_eq (v : ℝ) : bill v =
    (v^4/216+v^6/700+v^8/15000)*exp (-(2/5)*v^2) +
    (3/100*v^4+v^6/1000+v^8/100000)*bell v := by
  unfold bill blend gm
  rw [bell_eq]
  ring

theorem bill_tail (v : ℝ) :
    (v^6/1000+v^8/100000)*bell v ≤ bill v := by
  rw [bill_eq]
  have h := bell_pos v
  apply le_add_of_nonneg_of_le (by positivity)
  exact mul_le_mul_of_nonneg_right (by linarith only [show 0 ≤ v^4 by positivity]) h.le

theorem bill_center (ht : 24/5 ≤ t) (v : ℝ) :
    2*|v|^3/(3*t^3)*(3/4*v^2+1/24*v^4) ≤ v^4/216+v^6/700+v^8/15000 := by
  have ht₀ : 0 < t := by linarith only [ht]
  have h : |v| ≤ 1+v^2/4 := by
    have h := sq_nonneg (|v|-2)
    rw [sub_sq,sq_abs] at h
    linarith
  have h' : |v|^3 ≤ (1+v^2/4)*v^2 := by
    rw [pow_succ,sq_abs,mul_comm]
    exact mul_le_mul_of_nonneg_right h (sq_nonneg _)
  have hh : 2*|v|^3/(3*t^3) ≤ (1+v^2/4)*v^2/165 := by
    apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h'
      (show (0:ℝ) ≤ 2 by norm_num)) (by positivity : 0 ≤ 3*t^3)).trans
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have ht₃ : 330 ≤ 3*t^3 := by
      linarith only [pow_le_pow_left₀ (by norm_num) ht 3]
    linarith only [mul_le_mul_of_nonneg_left ht₃ (show 0 ≤ (1+v^2/4)*v^2 by positivity)]
  apply (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ 3/4*v^2+1/24*v^4)).trans
  rw [← sub_nonneg]
  ring_nf
  positivity

end SmallCaps.Tilt

import EvenKhintchine.SliceTaylor
import EvenKhintchine.SliceFarPoly

noncomputable section
namespace EK.Slice
open Real Set

variable {q s y t : ℝ}

theorem cubic_weights {b : ℝ} (r : Jet b) (y : ℝ) :
    r.herm y = (2-y)*(y+1)^2/4*r.f 1+(2+y)*(y-1)^2/4*r.f (-1)+
      (y+1)^2*(y-1)/4*r.g 1+(y-1)^2*(y+1)/4*r.g (-1) := by
  unfold Jet.herm Jet.mean Jet.thirdCoeff Jet.first Jet.second basis
  ring

theorem cubic_floor (hq : 0 < q) (hu : q < 1) (hs : 0 < s)
    (hv : s ≤ 1/3) (hy : 1 ≤ s*y) :
    cubic q (s*y)-factor q*price q (s*y) ≤ (curve hq hs).herm y := by
  have h0 : 0 < y := pos_of_mul_pos_right (zero_lt_one.trans_le hy) hs.le
  have h1 : 3 ≤ y := by nlinarith
  have h2 : 0 ≤ y-1 := by linarith
  have h3 : 0 ≤ y-2 := by linarith
  have h4 : 0 ≤ 1/9-s^2 := by nlinarith
  have hd := sub_pos.mpr hu
  have a := factor_pos hq
  obtain ⟨h5,h6⟩ := fourth_sides hq hu hs hv
  have hl := mul_le_mul_of_nonneg_left h5
    (by positivity : 0 ≤ (y-2)*(y+1)^2)
  have hr := mul_le_mul_of_nonneg_left h6
    (by positivity : 0 ≤ (2+y)*(y-1)^2)
  have dl := mul_le_mul_of_nonneg_left (derivative_floor hq hu hv)
    (by positivity : 0 ≤ s*(y+1)^2*(y-1))
  have dr := mul_le_mul_of_nonneg_left (derivative_floor hq hu (by linarith : -s ≤ 1/3))
    (by positivity : 0 ≤ s*(y-1)^2*(y+1))
  have he : cubic q (s*y)-factor q*(1-q)*(2*s^4*y^2-s^4+2*s^5*y*(y^2-1)) ≤
      (curve hq hs).herm y := by
    rw [cubic_weights]
    simp only [curve,mul_one,mul_neg]
    unfold fourth cubic factor at hl hr
    unfold factor slope at dl dr
    unfold cubic factor
    linarith only [hl,hr,dl,dr]
  apply le_trans _ he
  have hn := mul_nonneg h4 (show 0 ≤ (s*y)^2*(2+2*(s*y)) by positivity)
  apply sub_le_sub_left
  unfold price
  linarith only [mul_le_mul_of_nonneg_left hn (mul_nonneg a.le hd.le),
    show 0 ≤ factor q*(1-q)*s^4*(1+2*s*y) by positivity]

theorem far_end (hq : 0 < q) (hu : q < 1) (ht : 1 ≤ t) :
    |1-t|^(q+2) ≤ cubic q t-factor q*price q t+
      factor q*(allowance q t+tangent q t*t^4) := by
  have hr := sub_nonneg.mpr ht
  have hd := denom_pos hq.le hu.le hr
  have h := pade_upper hq hu.le hr
  rw [show |1-t|=t-1 by rw [abs_sub_comm,abs_of_nonneg hr],
    rpow_add_of_nonneg hr hq.le (by norm_num : (0:ℝ) ≤ 2),rpow_two]
  apply le_trans (mul_le_mul_of_nonneg_right h (sq_nonneg _))
  have hh := mul_le_mul_of_nonneg_left (far_polynomial hq.le hu.le ht) hq.le
  unfold farPolynomial at hh
  unfold pade cubic factor
  apply le_of_mul_le_mul_right _ hd
  rw [mul_assoc,show (t-1)^2*denom q (t-1)=denom q (t-1)*(t-1)^2 by ring,
    ← mul_assoc,sub_mul,div_mul_cancel₀ _ hd.ne']
  linarith only [hh]

def far (q t : ℝ) := tangent q t+farCoeff q*t^2

theorem far_right (hq : 0 < q) (hu : q < 1) (hs : 0 < s)
    (hv : s ≤ 1/3) (ht : 1 ≤ s*y) :
    |1-s*y|^(q+2) ≤ (curve hq hs).herm y + factor q*s^4*weight y*far q (s*y) := by
  have h0 : 0 < s*y := zero_lt_one.trans_le ht
  have h1 : 0 ≤ 2-q := by linarith
  have h2 : tangent q (s*y) ≤ 0 := by
    unfold tangent
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  have h3 : 0 ≤ farCoeff q := by unfold farCoeff;positivity
  have h4 : 0 ≤ (s*y)^2-1/9 := by nlinarith
  have hw : s^4*weight y=((s*y)^2-s^2)^2 := by unfold weight;ring
  have hl : ((s*y)^2-1/9)^2 ≤ s^4*weight y := by
    rw [hw]
    exact pow_le_pow_left₀ h4 (by nlinarith) _
  have hr : s^4*weight y ≤ (s*y)^4 := by
    rw [hw,show (s*y)^4=((s*y)^2)^2 by ring]
    exact pow_le_pow_left₀ (by nlinarith) (sub_le_self _ (sq_nonneg _)) _
  have hf := far_end hq hu ht
  unfold allowance at hf
  unfold far
  linarith only [hf,cubic_floor hq hu hs hv ht,mul_le_mul_of_nonneg_left hl
    (mul_nonneg (factor_pos hq).le (mul_nonneg h3 (sq_nonneg (s*y)))),
    mul_le_mul_of_nonpos_left hr (mul_nonpos_of_nonneg_of_nonpos (factor_pos hq).le h2)]

theorem other_layers (hq : 0 < q) (hu : q < 1) (hs : 0 < s) (hv : s ≤ 1/3) (y : ℝ) :
    |1-s*y|^(q+2) ≤ (curve hq hs).herm y + factor q*s^4*weight y*far q (s*y) := by
  rcases le_total (s*y) 1 with ht|ht
  · have hw : 0 ≤ weight y := sq_nonneg _
    have hp := factor_pos hq
    have hf : 0 ≤ farCoeff q := by unfold farCoeff;linarith
    apply le_trans (curve_tangent hq hu.le hs (by linarith) ht)
    exact add_le_add_right (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (mul_nonneg hf (sq_nonneg _))) (by positivity)) _
  · exact far_right hq hu hs hv ht

end EK.Slice

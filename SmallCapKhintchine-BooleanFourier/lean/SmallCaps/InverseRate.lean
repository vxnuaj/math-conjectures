import SmallCaps.InverseSharp

noncomputable section
namespace SmallCaps.QI
open Real Finset
variable {k : ℕ} {t x d b : ℝ} {o : Bool}

/-! A uniform version of the first-order perturbation expansion.
The exponent obstruction itself uses only prof_limit. -/

theorem flat_error (hk : 0 < k) (ho : parity o k) :
    |deviation (Tilt.equalRow k) + sign o/4| ≤ 24*(1/(k:ℝ)) := by
  have hp : 0 < (k:ℝ) := by positivity
  have hc := c_bounds.2.2
  let B := 1 / √(k:ℝ)
  have hb : 0 < B := by unfold B; positivity
  have hs : B^2 = 1/(k:ℝ) := by unfold B; rw [div_pow,one_pow,sq_sqrt hp.le]
  have hu : B ≤ 1 := by
    apply le_of_sq_le_sq _ zero_le_one
    rw [hs,one_pow,div_le_iff₀ hp,one_mul]
    exact_mod_cast hk
  have hw := walk_linear ho hb hu (by rw [hs]; field_simp)
  rw [mean_ones ho,← mAbs,show B*mAbs k=moment (Tilt.equalRow k) by
    rw [flat_moment]; unfold B; ring,show B^4 = (B^2)^2 by ring,hs] at hw
  apply le_of_mul_le_mul_left _ (show 0 < c₀*(1/(k:ℝ)) by positivity)
  rw [← abs_of_pos (show 0 < c₀*(1/(k:ℝ)) by positivity),← abs_mul,
    abs_of_pos (show 0 < c₀*(1/(k:ℝ)) by positivity)]
  rw [show c₀*(1/(k:ℝ))*(deviation (Tilt.equalRow k)+sign o/4) =
      moment (Tilt.equalRow k)-c₀*(1-sign o*(1/(k:ℝ))/4) by
    rw [deviation,Tilt.equalRow_fourth hk]; field_simp; ring]
  exact hw.trans (by linarith only [mul_le_mul_of_nonneg_right c_half (sq_nonneg (1/(k:ℝ)))])

theorem correction_error (hx : 0 < x) (hu : x ≤ 1)
    (hd : |d+sign o/4| ≤ 24*x) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    let v := √(1+x*t^2)
    |(d+b+x*d*b-t^2/(v+1))*(1+x*t^2)^2/((1+x*t^4)*v) -
      (-sign o/4+b-t^2/2)| ≤ 206*x := by
  let v := √(1+x*t^2)
  let p := (1+x*t^2)^2/((1+x*t^4)*v)
  have h2 := pow_le_one₀ ht ht' (n := 2)
  have h4 := pow_le_one₀ ht ht' (n := 4)
  have hw : 1+x*t^2 ≤ 1+x := by linarith only [mul_le_mul_of_nonneg_left h2 hx.le]
  have he : 1+x*t^4 ≤ 1+x := by linarith only [mul_le_mul_of_nonneg_left h4 hx.le]
  have hv : v^2 = 1+x*t^2 := sq_sqrt (by positivity)
  have hv₁ : 1 ≤ v := by
    apply le_of_sq_le_sq _ (sqrt_nonneg _)
    linarith only [hv,show 0 ≤ x*t^2 by positivity]
  have hv₂ : v ≤ 1+x := by nlinarith only [hv,hw,hx]
  have hc : (1+x)^2 ≤ 1+3*x := by nlinarith only [hx,hu]
  have hN : 1 ≤ (1+x*t^2)^2 := one_le_pow₀ (by linarith only [show 0 ≤ x*t^2 by positivity])
  have hN' := (pow_le_pow_left₀ (by positivity) hw 2).trans hc
  have hM : 1 ≤ (1+x*t^4)*v := one_le_mul_of_one_le_of_one_le
    (by linarith only [show 0 ≤ x*t^4 by positivity]) hv₁
  have hM' : (1+x*t^4)*v ≤ 1+3*x :=
    (mul_le_mul he hv₂ (zero_le_one.trans hv₁) (by positivity)).trans (by rwa [← sq])
  have hp : |p-1| ≤ 3*x := by
    unfold p
    rw [div_sub_one (zero_lt_one.trans_le hM).ne',abs_div,abs_of_pos (zero_lt_one.trans_le hM)]
    apply (div_le_self (abs_nonneg _) hM).trans
    exact abs_le.mpr (by constructor <;> linarith only [hN,hN',hM,hM'])
  have hp' : |p| ≤ 4 := abs_le.mpr (by constructor <;> linarith only [(abs_le.mp hp).1,(abs_le.mp hp).2,hu])
  have hs := abs_le.mp (abs_sign o).le
  have hd' : |d| ≤ 25 := by
    exact abs_le.mpr (by constructor <;> linarith only [(abs_le.mp hd).1,(abs_le.mp hd).2,hu,hs.1,hs.2])
  have hdb : |x*d*b| ≤ 25*x := by
    rw [abs_mul,abs_mul,abs_of_pos hx,abs_of_nonneg hb]
    exact (mul_le_of_le_one_right (by positivity) hb').trans
      (by linarith only [mul_le_mul_of_nonneg_left hd' hx.le])
  have ht₂ : 0 ≤ t^2/2-t^2/(v+1) :=
    sub_nonneg.mpr (div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) (by linarith only [hv₁]))
  have ht₃ : t^2/2-t^2/(v+1) ≤ x := by
    have hh := mul_le_mul h2 (sub_le_iff_le_add.mpr (show v ≤ x+1 by linarith only [hv₂]))
      (sub_nonneg.mpr hv₁) zero_le_one
    field_simp
    linarith only [hh,mul_le_mul_of_nonneg_left hv₁ hx.le,hx]
  let u := -sign o/4+b-t^2/2
  let w := d+b+x*d*b-t^2/(v+1)
  have hw' : |w-u| ≤ 50*x := by
    unfold w u
    exact abs_le.mpr (by constructor <;> linarith only [ht₂,ht₃,(abs_le.mp hd).1,(abs_le.mp hd).2,
      (abs_le.mp hdb).1,(abs_le.mp hdb).2,hx])
  have hu' : |u| ≤ 2 := by
    unfold u
    exact abs_le.mpr (by constructor <;> linarith only [hs.1,hs.2,h2,sq_nonneg t,hb,hb'])
  change |w*(1+x*t^2)^2/((1+x*t^4)*v)-u| ≤ _
  rw [mul_div_assoc,show w*p-u=(w-u)*p+u*(p-1) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  exact (add_le_add (mul_le_mul hw' hp' (abs_nonneg _) (by positivity))
    (mul_le_mul hu' hp (abs_nonneg _) (by norm_num))).trans_eq (by ring)

theorem perturbation_rate (hk : 0 < k) (ho : parity o k) (ht : 0 ≤ t) (hu : t ≤ 1) :
    |endpointGap o (pert k t) - profileLoss o t| ≤ 824/(k:ℝ) := by
  have hp : 0 < (k:ℝ) := by positivity
  have hx : 0 < 1/(k:ℝ) := by positivity
  have hx' : 1/(k:ℝ) ≤ 1 := by
    rw [div_le_iff₀ hp,one_mul]
    exact_mod_cast hk
  have hb : 0 ≤ rate o t ∧ rate o t ≤ 1 := by unfold rate; split <;> simp [ht,hu]
  have hh := correction_error hx hx' (flat_error hk ho) hb.1 hb.2 ht hu
  have he : |deviation (pert k t) - (-sign o/4+rate o t-t^2/2)| ≤ 206*(1/(k:ℝ)) := by
    rw [deviation,(pert_expr hk ho ht hu).1,(pert_expr hk ho ht hu).2,correction_eq hx]
    exact hh
  rw [deviation_eq,profileLoss,show 1+4*sign o*deviation (pert k t)-4*sign o*(rate o t-t^2/2) =
    4*sign o*(deviation (pert k t)-(-sign o/4+rate o t-t^2/2)) by linarith only [sign_sq o],
    abs_mul,abs_mul,abs_sign,abs_of_pos (by norm_num : (0:ℝ) < 4)]
  exact (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 4*1)).trans_eq (by ring)

end SmallCaps.QI

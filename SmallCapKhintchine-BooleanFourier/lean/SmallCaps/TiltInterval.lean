import SmallCaps.TiltCube

noncomputable section
namespace SmallCaps.Tilt
open Real Finset MeasureTheory
variable {n : ℕ} {a : Vec n} {t v l r : ℝ}

/-! Local Fourier mass on arbitrary intervals, with no restriction on the
dimension or on the sign of the tilt. Maximize the damping exponent on
the interval and apply the central estimate to differences. -/

def tiltedCF (a : Vec n) (t v : ℝ) : ℂ :=
  (∑ x, Complex.exp (ray t v * ↑(lin a x))) /
    (∑ x, Complex.exp (ray t 0 * ↑(lin a x)))

theorem tilted_norm (a : Vec n) (t v : ℝ) : ‖tiltedCF a t v‖ = ‖psi a t v‖ := by
  have hp : 0 < ∏ i, cosh (t*a i) := prod_pos (fun i _ => cosh_pos _)
  have hn : (2:ℂ)^n * ↑(∏ i, cosh (t*a i)) ≠ 0 := mul_ne_zero (by simp) (by exact_mod_cast hp.ne')
  rw [tiltedCF,cosh_prod,cosh_prod,psi,norm_mul,rot_norm,one_mul]
  simp only [mul_zero,factor,cos_zero,sin_zero,Complex.ofReal_zero,Complex.ofReal_one,
    zero_mul,add_zero,prod_const_one,mul_one,mul_div_cancel_left₀ _ hn]

def intervalRate := 5 / (24 * cosh 2 ^ 2)

theorem intervalRate_pos : 0 < intervalRate := by
  have := cosh_pos 2
  unfold intervalRate
  positivity

theorem damping_local (x y : ℝ) :
    y^2 - y^4/3 - x^2*y^2/4 ≤ -2 * cosh 2^2 * damping x y := by
  unfold damping
  by_cases hx : x^2 ≤ 4
  · have hc : cosh x ≤ cosh 2 := cosh_le_cosh.mpr
      (by rw [abs_of_pos (by norm_num : (0:ℝ) < 2)]
          exact abs_le_of_sq_le_sq (by linarith) (by norm_num))
    have hh : 1 ≤ cosh 2^2 * variance x := by
      rw [variance_eq,← mul_div_assoc,mul_one,one_le_div (sq_pos_of_pos (cosh_pos _))]
      exact pow_le_pow_left₀ (cosh_pos _).le hc 2
    linarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg (sin y)),
      sin_sq_lower y,mul_nonneg (sq_nonneg x) (sq_nonneg y)]
  have hv := variance_pos x
  linarith only [mul_le_mul_of_nonneg_right (le_of_not_ge hx) (sq_nonneg y),
    show 0 ≤ y^4 by positivity,show 0 ≤ cosh 2^2 * (variance x * sin y^2) by positivity]

theorem interval_decay (ha : normSq a = 1) (ht : t^2*fourth a ≤ 1)
    (hv : v^2*fourth a ≤ 1) : decay a t v ≤ -intervalRate*v^2 := by
  have hs : normSq a*v^2 - fourth a*v^4/3 - t^2*fourth a*v^2/4 ≤
      -2 * cosh 2^2 * decay a t v := by
    unfold normSq fourth decay
    rw [sum_mul,sum_mul,sum_div,← sum_sub_distrib,mul_sum,sum_mul,sum_div,
      ← sum_sub_distrib,mul_sum]
    apply sum_le_sum
    intro i _
    linarith only [damping_local (t*a i) (a i*v)]
  rw [ha] at hs
  have := cosh_pos 2
  unfold intervalRate
  field_simp
  linarith only [hs,mul_le_mul_of_nonneg_right ht (sq_nonneg v),
    mul_le_mul_of_nonneg_right hv (sq_nonneg v)]

theorem interval_point (ha : normSq a = 1) (ht : t^2*fourth a ≤ 1)
    (hv : v^2*fourth a ≤ 1) : ‖tiltedCF a t v‖ ≤ exp (-intervalRate*v^2) := by
  rw [tilted_norm]
  exact (psi_bound _ _ _).trans (exp_le_exp.mpr (interval_decay ha ht hv))

theorem decay_diff (a : Vec n) (t v w : ℝ) :
    2*decay a t v + 2*decay a t w ≤ decay a t (v-w) := by
  unfold decay
  rw [mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have hh (x y : ℝ) : sin (x-y)^2 ≤ 2*(sin x^2 + sin y^2) := by
    rw [sin_sub]
    linarith only [sq_nonneg (sin x*cos y + cos x*sin y),
      mul_le_mul_of_nonneg_left (cos_sq_le_one y) (sq_nonneg (sin x)),
      mul_le_mul_of_nonneg_left (cos_sq_le_one x) (sq_nonneg (sin y))]
  unfold damping
  rw [mul_sub]
  linarith only [mul_le_mul_of_nonneg_left (hh (a i*v) (a i*w)) (variance_pos (t*a i)).le]

theorem interval_mass (ha : normSq a = 1) (ht : t^2*fourth a ≤ 1)
    (hl : l ≤ r) (hr : (r-l)^2*fourth a ≤ 1) :
    (∫ v in Set.Icc l r, ‖tiltedCF a t v‖) ≤ √(π / (intervalRate / 4)) := by
  have hc : Continuous (decay a t) := by unfold decay damping; fun_prop
  obtain ⟨w,hw,hm⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hl) hc.continuousOn
  have hb := intervalRate_pos
  have hi := (integrable_exp_neg_mul_sq (show 0 < intervalRate/4 by positivity)).comp_sub_right w
  simp_rw [tilted_norm]
  refine le_trans (setIntegral_mono_on (psi_cont a t).norm.integrableOn_Icc hi.integrableOn
    measurableSet_Icc ?_) ?_
  · intro v hv
    have hvw : (v-w)^2 ≤ (r-l)^2 := by
      have hh : |v-w| ≤ r-l := abs_le.mpr (by constructor <;> linarith [hv.1,hv.2,hw.1,hw.2])
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hh 2
    have hn : 0 ≤ fourth a := by unfold fourth; positivity
    have h := interval_decay ha ht ((mul_le_mul_of_nonneg_right hvw hn).trans hr)
    apply (psi_bound a t v).trans
    have he : decay a t v ≤ decay a t w := hm hv
    exact exp_le_exp.mpr (by linarith only [h,decay_diff a t v w,he])
  refine (setIntegral_le_integral hi (Filter.Eventually.of_forall fun v => (exp_pos _).le)).trans ?_
  rw [integral_sub_right_eq_self (fun x => exp (-(intervalRate/4)*x^2)),integral_gaussian]

end SmallCaps.Tilt

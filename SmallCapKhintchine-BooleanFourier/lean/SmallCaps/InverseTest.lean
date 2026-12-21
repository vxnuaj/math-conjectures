import SmallCaps.InverseTilt

noncomputable section
namespace SmallCaps.QI
open Real Finset Filter Topology MeasureTheory
variable {n k j m : ℕ} {x y z t a b r h s u v B c : ℝ} {o : Bool} {A d e w : Vec n} {p : Fin n → ℤ}

/-! Paired, translated Fejér kernels have no common zero. -/
theorem test_identity (y : ℝ) :
    y^2*test (1/4) y = 8*(1-cos (y/4)) := by
  by_cases hy : y=0
  · simp [hy]
  rw [test_eval (by norm_num) hy,show (1:ℝ)/4*y=y/4 by ring]
  field_simp
  ring

theorem paired (y : ℝ) : bump y ≤ 40*(test (1/4) y + test (1/4) (y+4*π)) := by
  have hp : (0:ℝ)<1/4 := by norm_num
  have h1 := test_identity (y+4*π)
  rw [show (y+4*π)/4 = y/4+π by ring,cos_add_pi] at h1
  have h2 : (y+4*π)^2 ≤ 512*(1+y^2) := by
    linarith only [sq_nonneg (y-4*π),sq_nonneg y,
      pow_le_pow_left₀ pi_pos.le pi_lt_four.le 2]
  have h3 : y^2 ≤ 512*(1+y^2) := by linarith only [sq_nonneg y]
  unfold bump
  rw [div_le_iff₀ (by positivity)]
  linarith only [h1,test_identity y,mul_le_mul_of_nonneg_right h2 (test_nonneg hp (y+4*π)),
    mul_le_mul_of_nonneg_right h3 (test_nonneg hp y)]

def tested (w d : Vec n) (a c t : ℝ) :=
  E (fun x => exp (lin w x) * (tent (1/4) t*cos ((a*lin d x+c)*t)))

theorem tested_cont (w d : Vec n) (a c : ℝ) : Continuous (tested w d a c) := by
  unfold tested E tent
  fun_prop

theorem tested_int (w d : Vec n) (a c : ℝ) :
    (∫ t in -((1:ℝ)/4)..1/4, tested w d a c t) =
      E (fun x => exp (lin w x)*test (1/4) (a*lin d x+c)) := by
  unfold tested test
  rw [interval_E (fun x t => exp (lin w x) * (tent (1/4) t*cos ((a*lin d x+c)*t)))
    (fun x => Continuous.intervalIntegrable (by unfold tent; fun_prop) _ _)]
  simp_rw [intervalIntegral.integral_const_mul]

theorem Central.tested_upper (H : Central d B) (hw : normSq w ≤ 1) (ha : 0 < a)
    (hu : a ≤ 1) (c : ℝ) :
    E (fun x => exp (lin w x)*test (1/4) (a*lin d x+c)) ≤ 18*(B/a) := by
  have hb := H.pos
  have hr : 0 < 2*B/a := by positivity
  have hp : (0:ℝ) < 1/4 := by norm_num
  have h (t : ℝ) (ht : t ∈ box) : tested w d a c t ≤ 3*QI.normal (2*B/a) 0 t := by
    unfold tested
    simp_rw [mul_left_comm (exp _) (tent _ _)]
    rw [E_mul]
    apply (mul_le_mul_of_nonneg_left (H.cos_bound hw ha hu ht c) (tent_pos hp ht)).trans
    exact mul_le_of_le_one_left (mul_nonneg (by norm_num) (normal_pos _ _ _).le) (tent_le hp _)
  rw [← tested_int]
  obtain ⟨hi,he⟩ := normal_int hr 0
  have hi' := hi.const_mul (3:ℝ)
  apply (intervalIntegral.integral_mono_on (neg_le_self hp.le)
    ((tested_cont _ _ _ _).intervalIntegrable _ _) hi'.intervalIntegrable h).trans
  apply le_trans (Tilt.full_bound (neg_le_self hp.le) hi'
    (fun x => mul_nonneg (by norm_num) (normal_pos _ _ _).le))
  rw [integral_const_mul,he]
  have hm : Tilt.mass0 ≤ 3 := sqrt_le_iff.mpr ⟨by norm_num,by linarith [pi_lt_four]⟩
  rw [show 18*(B/a) = 3*(2*B/a*3) by ring]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm hr.le) (by norm_num)


theorem Central.tilted (H : Central d B) (hw : normSq w ≤ 1) (ha : 0 < a)
    (hu : a ≤ 1) :
    E (fun x => exp (lin w x)*bump (a*lin d x)) ≤ 1440*(B/a) := by
  have h := H.tested_upper hw ha hu 0
  simp only [add_zero] at h
  have he := H.tested_upper hw ha hu (4*π)
  apply le_trans _ (show 40*(E (fun x => exp (lin w x)*test (1/4) (a*lin d x))+
      E (fun x => exp (lin w x)*test (1/4) (a*lin d x+4*π))) ≤ 1440*(B/a) by
        linarith only [h,he])
  rw [← E_add,← E_mul]
  apply E_le
  intro x
  rw [← mul_add,mul_left_comm 40]
  exact mul_le_mul_of_nonneg_left (paired _) (exp_pos _).le

theorem sh_sq (x : ℝ) : x^2 ≤ sinh x^2 := by
  rcases le_total 0 x with hx|hx
  · exact pow_le_pow_left₀ hx (self_le_sinh_iff.mpr hx) _
  simpa only [sinh_neg,neg_sq] using pow_le_pow_left₀ (neg_nonneg.mpr hx)
    (self_le_sinh_iff.mpr (neg_nonneg.mpr hx)) 2

theorem add_exp (x : ℝ) : 1+x^2 ≤ exp x+exp (-x) := by
  have h := cosh_two_mul (x/2)
  rw [mul_div_cancel₀ _ (by norm_num),cosh_eq] at h
  linarith only [h,sh_sq (x/2),cosh_sq_sub_sinh_sq (x/2)]

theorem Row.local_moment (H : Row d B) (hw : normSq w ≤ 1) (ha : 0 < a)
    (hu : a ≤ 1) :
    E (fun x => (1+lin w x^2)*bump (a*lin d x)) ≤ 2880*(B/a) := by
  have h := H.central.tilted hw ha hu
  have he := H.central.tilted (w := -w) (by simpa [normSq] using hw) ha hu
  apply le_trans _ (show E (fun x => exp (lin w x)*bump (a*lin d x)) +
      E (fun x => exp (lin (-w) x)*bump (a*lin d x)) ≤ 2880*(B/a) by linarith only [h,he])
  rw [← E_add]
  apply E_le
  intro x
  rw [← add_mul,show lin (-w) x = -lin w x by simp [lin,neg_mul,sum_neg_distrib]]
  exact mul_le_mul_of_nonneg_right (add_exp _) (bump_pos _).le

end SmallCaps.QI


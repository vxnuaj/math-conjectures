import SmallCaps.InverseTest

noncomputable section
namespace SmallCaps.QI
open Finset Real Filter Topology Asymptotics
variable {n m k j r : ℕ} {δ ε B θ a b x y h z t v : ℝ}
    {d : Vec n} {f : Cube n → ℝ} {s : Finset (Fin n)}
variable {ι : Type*} {F : Filter ι} {N Mₙ : ι → ℕ}
    {A : (i : ι) → Vec (N i)} {fₙ : (i : ι) → Cube (N i) → ℝ}
    {Bₙ θₙ tₙ yₙ zₙ δₙ : ι → ℝ}

open MeasureTheory
open Complex (I)
variable {w : Vec n}

/-- The loss in the real tilt pays for fixed damping at every frequency.
There is no restriction on the size of the tilt. -/
theorem sharp_factor (x y : ℝ) :
    ‖Complex.cosh ((x:ℂ)+y*I)‖ ≤ exp (x^2/2-sin y^2/16) := by
  rw [Tilt.factor_cosh,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (cosh_pos _)]
  apply (mul_le_mul_of_nonneg_left (Tilt.factor_bound x y) (cosh_pos _).le).trans
  conv_lhs => lhs; rw [← exp_log (cosh_pos x)]
  rw [← exp_add,Tilt.damping,Tilt.variance,exp_le_exp]
  obtain ⟨h,h'⟩ := Tilt.scalar_bounds x
  unfold Tilt.loss at h'
  have he : 2*tanh x^2-1 ≤ 12*(x^2/2-log (cosh x)) := by
    linarith only [h,h',sq_nonneg (1-tanh x^2),
      mul_le_mul_of_nonneg_right (Tilt.tanh_le_square x) (sq_nonneg (tanh x))]
  have hn : 0 ≤ x^2/2-log (cosh x) := by
    linarith only [h,h',mul_nonneg (sq_nonneg x) (sq_nonneg (tanh x))]
  have hy : sin y^2 ≤ 1 := by linarith only [sq_nonneg (cos y),sin_sq_add_cos_sq y]
  linarith only [mul_le_mul_of_nonneg_right he (sq_nonneg (sin y)),
    mul_le_of_le_one_right hn hy,mul_le_mul_of_nonneg_right (tanh_sq_lt_one x).le
      (sq_nonneg (sin y)),sq_nonneg (sin y)]

theorem sharp_product (w d : Vec n) (t : ℝ) :
    ‖mixed w d t‖ ≤ exp (normSq w/2-diss d t/16) := by
  rw [mixed,norm_prod,normSq,diss,sum_div,sum_div,← sum_sub_distrib,exp_sum]
  exact prod_le_prod (fun _ _ => norm_nonneg _) (fun _ _ => sharp_factor _ _)

theorem sharp_real (w d : Vec n) (t c : ℝ) :
    E (fun x => exp (lin w x)*cos (lin d x*t+c)) ≤ exp (normSq w/2-diss d t/16) := by
  have he (x : Cube n) : exp (lin w x)*cos (lin d x*t+c) =
      (Tilt.rot c * Complex.exp ((lin w x:ℂ) + ↑(lin d x*t)*I)).re := by
    rw [Tilt.rot,← Complex.exp_add,Complex.exp_re]
    simp [add_comm]
  simp_rw [E,he,← Complex.re_sum,← mul_sum,mixed_sum]
  rw [mul_left_comm,← Complex.ofReal_ofNat (n := 2),← Complex.ofReal_pow,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  rw [mul_div_cancel_left₀ _ (by positivity)]
  apply (Complex.re_le_norm _).trans
  rw [norm_mul,Tilt.rot_norm,one_mul]
  exact sharp_product _ _ _

theorem Central.sharp_cos (H : Central d B) (w : Vec n)
    (ht : t ∈ box) (c : ℝ) :
    E (fun x => exp (lin w x)*cos ((1*lin d x+c)*t)) ≤
      exp (normSq w/2)*QI.normal (4*B) 0 t := by
  have hh : |t| ≤ 1/2 := (show |t| ≤ 1/4 from abs_le.mpr ht).trans (by norm_num)
  simp_rw [one_mul,add_mul]
  apply (sharp_real w d t (c*t)).trans
  have hb := H.pos
  rw [normal_zero,env,← exp_add,exp_le_exp,show t/(4*B)=(t/B)/4 by field_simp]
  linarith only [H.center hh,sq_nonneg (t/B)]

theorem Central.sharp_test (H : Central d B) (w : Vec n) (c : ℝ) :
    E (fun x => exp (lin w x)*test (1/4) (1*lin d x+c)) ≤ exp (normSq w/2)*(4*B*3) := by
  have hb := H.pos
  have hr : 0 < 4*B := by positivity
  have hp : (0:ℝ) < 1/4 := by norm_num
  have h (t : ℝ) (ht : t ∈ box) : tested w d 1 c t ≤ exp (normSq w/2)*QI.normal (4*B) 0 t := by
    unfold tested
    simp_rw [mul_left_comm (exp _) (tent _ _)]
    rw [E_mul]
    apply (mul_le_mul_of_nonneg_left (H.sharp_cos w ht c) (tent_pos hp ht)).trans
    exact mul_le_of_le_one_left (mul_nonneg (exp_pos _).le (normal_pos _ _ _).le) (tent_le hp _)
  rw [← tested_int]
  obtain ⟨hi,he⟩ := normal_int hr 0
  have hi' := hi.const_mul (exp (normSq w/2))
  apply (intervalIntegral.integral_mono_on (neg_le_self hp.le)
    ((tested_cont _ _ _ _).intervalIntegrable _ _) hi'.intervalIntegrable h).trans
  apply le_trans (Tilt.full_bound (neg_le_self hp.le) hi'
    (fun x => mul_nonneg (exp_pos _).le (normal_pos _ _ _).le))
  rw [integral_const_mul,he]
  have hm : Tilt.mass0 ≤ 3 := sqrt_le_iff.mpr ⟨by norm_num,by linarith [pi_lt_four]⟩
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm hr.le) (exp_pos _).le


theorem Central.sharp_tilt (H : Central d B) (w : Vec n) :
    E (fun x => exp (lin w x)*bump (1*lin d x)) ≤ 960*B*exp (normSq w/2) := by
  have h := H.sharp_test w 0
  simp only [add_zero] at h
  have he := H.sharp_test w (4*π)
  apply le_trans _ (show 40*(E (fun x => exp (lin w x)*test (1/4) (1*lin d x))+
      E (fun x => exp (lin w x)*test (1/4) (1*lin d x+4*π))) ≤ 960*B*exp (normSq w/2) by
        linarith only [h,he])
  rw [← E_add,← E_mul]
  apply E_le
  intro x
  rw [← mul_add,mul_left_comm 40]
  exact mul_le_mul_of_nonneg_left (paired _) (exp_pos _).le


end SmallCaps.QI


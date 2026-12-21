import SmallCaps.InverseTent

noncomputable section
namespace SmallCaps.QI
open Real Finset Filter Topology MeasureTheory
variable {n k j m : ℕ} {x y z t a b r h s u v B c : ℝ} {o : Bool} {A d e w : Vec n} {p : Fin n → ℤ}

theorem shifted_E (d w : Vec n) (t : ℝ) :
    shifted d w t = E fun x => cos (lin d x*t + lin w x) := by
  let a : Vec n := fun i => d i*t+w i
  have he : cubeCos a 1 = shifted d w t := by simp [signed_prod,shifted,a]
  rw [← he,cubeCos]
  congr 1
  funext x
  rw [mul_one]
  congr 1
  simp only [lin,a,add_mul,sum_add_distrib,sum_mul]
  apply congrArg (· + _)
  exact sum_congr rfl fun _ _ => by ring

theorem test_mod (b y z : ℝ) :
    (∫ t in -b..b, tent b t*cos (y*t+z)) = test b y*cos z := by
  let f := fun t => tent b t*cos (y*t+z)
  have hf : Continuous f := by unfold f tent; fun_prop
  have he : (∫ t in -b..b, f (-t)) = ∫ t in -b..b, f t := by
    rw [intervalIntegral.integral_comp_neg,neg_neg]
  have h (t : ℝ) : f t+f (-t) = 2*(tent b t*cos (y*t)*cos z) := by
    simp only [f,tent_neg,mul_neg,cos_add,cos_neg,sin_neg]
    ring
  have h' := intervalIntegral.integral_add (μ := volume) (hf.intervalIntegrable (-b) b)
    ((hf.comp continuous_neg).intervalIntegrable (-b) b)
  change (∫ t in -b..b, f t+f (-t)) =
    (∫ t in -b..b, f t)+(∫ t in -b..b, f (-t)) at h'
  simp_rw [h] at h'
  rw [he,intervalIntegral.integral_const_mul,intervalIntegral.integral_mul_const] at h'
  change (∫ t in -b..b, f t) = _
  unfold test
  linarith only [h']

def modAvg (d w : Vec n) (b : ℝ) := ∫ t in -b..b, tent b t*shifted d w t

theorem modAvg_eq (d w : Vec n) (b : ℝ) :
    modAvg d w b = E fun x => test b (lin d x)*cos (lin w x) := by
  unfold modAvg
  simp_rw [shifted_E,← E_mul]
  rw [interval_E (fun x t => tent b t*cos (lin d x*t+lin w x))
    (fun x => Continuous.intervalIntegrable (by unfold tent; fun_prop) _ _)]
  simp_rw [test_mod]

theorem average_eq (d : Vec n) (b u : ℝ) :
    average d b u = E fun x => test b (lin d x)*cos (u*lin d x) := by
  have he (y t : ℝ) : y*(u+t) = y*t+u*y := by ring
  unfold average cubeCos
  simp_rw [← E_mul,he]
  rw [interval_E (fun x t => tent b t*cos (lin d x*t+u*lin d x))
    (fun x => Continuous.intervalIntegrable (by unfold tent; fun_prop) _ _)]
  simp_rw [test_mod]

theorem average_zero (d : Vec n) (b : ℝ) :
    average d b 0 = E fun x => test b (lin d x) := by simp [average_eq]

theorem average_zero' (d : Vec n) (b : ℝ) : average d b 0 = modAvg d 0 b := by
  simp [average,modAvg,shifted_zero]

theorem test_weight (y : ℝ) : test (1/4) y*(1+|y|)^2 ≤ 64 := by
  rcases le_total |y| 1 with h|h
  · have he : (1+|y|)^2 ≤ 4 := by nlinarith [abs_nonneg y]
    linarith only [mul_le_mul_of_nonneg_right (test_upper (by norm_num : (0:ℝ) < 1/4) y)
      (sq_nonneg (1+|y|)),he]
  have hp : y ≠ 0 := abs_pos.mp (by linarith)
  have he : (1+|y|)^2 ≤ 4*y^2 := by nlinarith [sq_abs y]
  apply le_trans (mul_le_mul_of_nonneg_left he (test_nonneg (by norm_num : (0:ℝ) < 1/4) y))
  rw [test_eval (by norm_num) hp]
  field_simp
  linarith only [neg_one_le_cos (y/4)]

theorem test_gap (o : Bool) (y : ℝ) :
    test (1/4) y*osc o y ≤ 960*gap o y := by
  linarith only [mul_le_mul_of_nonneg_right (test_weight y) (gap_nonneg o y),
    mul_le_mul_of_nonneg_left (gap_test o y) (test_nonneg (by norm_num : (0:ℝ) < 1/4) y)]

theorem average_gap (d : Vec n) (o : Bool) :
    average d (1/4) 0 - sign o*average d (1/4) π ≤ 960*defect o d := by
  rw [average_zero,average_eq,← E_mul,← E_sub,defect,← E_mul]
  apply E_le
  intro x
  have he := test_gap o (lin d x)
  unfold osc at he
  linarith only [he]

end SmallCaps.QI


import SmallCaps.InverseFit

noncomputable section
namespace SmallCaps.QI
open Real Finset Filter Topology MeasureTheory
variable {n k j m : ℕ} {x y z t a b r h s u v B c : ℝ} {o : Bool} {A d e w : Vec n} {p : Fin n → ℤ}

def tent (b t : ℝ) := 1-|t| /b
def test (b y : ℝ) := ∫ t in -b..b, tent b t*cos (y*t)
def average (d : Vec n) (b u : ℝ) := ∫ t in -b..b, tent b t*cubeCos d (u+t)

theorem tent_cont (b : ℝ) : Continuous (tent b) := by unfold tent; fun_prop
theorem tent_zero (b : ℝ) : tent b 0 = 1 := by simp [tent]
theorem tent_neg (b t : ℝ) : tent b (-t) = tent b t := by simp [tent]
theorem tent_le (hb : 0 < b) (t : ℝ) : tent b t ≤ 1 :=
  sub_le_self _ (div_nonneg (abs_nonneg _) hb.le)
theorem tent_pos (hb : 0 < b) (ht : t ∈ Set.Icc (-b) b) : 0 ≤ tent b t :=
  sub_nonneg.mpr ((div_le_one hb).mpr (abs_le.mpr ht))

theorem int_tent (hb : 0 < b) :
    (∫ t in (0:ℝ)..b, (1-t/b)) = b/2 := by
  have hd (t : ℝ) : HasDerivAt (fun x => x-x^2/(2*b)) (1-t/b) t := by
    convert (hasDerivAt_id' t).fun_sub ((hasDerivAt_pow 2 t).div_const (2*b)) using 1 <;> try rfl
    norm_num
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  field_simp
  ring

theorem half_tent (hb : 0 < b) (hy : y ≠ 0) :
    (∫ t in (0:ℝ)..b, (1-t/b)*cos (y*t)) = (1-cos (b*y))/(b*y^2) := by
  let f := fun t : ℝ => (1-t/b)*sin (y*t)/y-cos (y*t)/(b*y^2)
  have hd (t : ℝ) : HasDerivAt f ((1-t/b)*cos (y*t)) t := by
    have h := (hasDerivAt_id' t).const_mul y
    have e := (((((hasDerivAt_id' t).div_const b).const_sub 1).mul h.sin).div_const y).sub
      (h.cos.div_const (b*y^2))
    convert e using 1 <;> try rfl
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp [f,hb.ne',mul_comm y b]
  ring

theorem int_even {f : ℝ → ℝ} (hc : Continuous f) (he : ∀ t, f (-t) = f t) (b : ℝ) :
    (∫ t in -b..b, f t) = 2*∫ t in (0:ℝ)..b, f t := by
  have h := intervalIntegral.integral_comp_neg (a := (0:ℝ)) (b := b) f
  simp only [he,neg_zero] at h
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (-b) 0)
    (hc.intervalIntegrable _ _),← h,two_mul]

theorem test_half (hb : 0 < b) (y : ℝ) :
    test b y = 2*∫ t in (0:ℝ)..b, (1-t/b)*cos (y*t) := by
  unfold test
  rw [int_even (by have := tent_cont b; fun_prop)
    (fun t => by rw [tent_neg,mul_neg,cos_neg])]
  congr 1
  apply intervalIntegral.integral_congr_Ioo_of_le hb.le
  intro t ht
  simp only [tent,abs_of_pos ht.1]

theorem test_zero (hb : 0 < b) : test b 0 = b := by
  rw [test_half hb]
  simp only [zero_mul,cos_zero,mul_one,int_tent hb]
  ring

theorem test_eval (hb : 0 < b) (hy : y ≠ 0) :
    test b y = 2*(1-cos (b*y))/(b*y^2) := by
  rw [test_half hb,half_tent hb hy,mul_div_assoc]

theorem test_nonneg (hb : 0 < b) (y : ℝ) : 0 ≤ test b y := by
  rcases eq_or_ne y 0 with hy|hy
  · rw [hy,test_zero hb]; exact hb.le
  rw [test_eval hb hy]
  exact div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr (cos_le_one _))) (by positivity)

theorem test_upper (hb : 0 < b) (y : ℝ) : test b y ≤ b := by
  rcases eq_or_ne y 0 with hy|hy
  · rw [hy,test_zero hb]
  rw [test_eval hb hy,div_le_iff₀ (by positivity)]
  linarith only [one_sub_sq_div_two_le_cos (x := b*y)]

end SmallCaps.QI


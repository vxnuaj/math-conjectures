import SmallCaps.InverseRow

noncomputable section
namespace SmallCaps.QI
open Real Finset Filter Topology MeasureTheory
variable {n k j m : ℕ} {x y z t a b r h s u v B c : ℝ} {o : Bool} {d e w : Vec n}

/-! A sixth-order product error, global in frequency. -/
theorem difference {f g p v : Vec n}
    (hf : ∀ i, |f i| ≤ exp (v i)) (hg : ∀ i, |g i| ≤ exp (v i))
    (hp : ∀ i, |f i-g i| ≤ p i) (hv : ∀ i, -1 ≤ v i) :
    |(∏ i, f i) - ∏ i, g i| ≤ (∑ i, p i)*exp ((∑ i, v i)+1) := by
  have he := Tilt.prod_diff (f := fun i => (f i:ℂ)) (g := fun i => (g i:ℂ))
    (p := p) (d := v) (e := 1) (fun i => by simpa using hf i) (fun i => by simpa using hg i)
    (fun i => by rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]; exact hp i) hv univ
  rw [← Complex.ofReal_prod,← Complex.ofReal_prod,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at he
  exact he

theorem model_total (d : Vec n) (t : ℝ) :
    (∑ i, model (d i*t)) = -(normSq d*t^2/2+fourth d*t^4/12) := by
  simp only [model,normSq,fourth,mul_pow,sum_neg_distrib,sum_add_distrib,
    sum_mul,sum_div]

theorem approx (d : Vec n) (t : ℝ) :
    |cubeCos d t-exp (-(normSq d*t^2/2+fourth d*t^4/12))| ≤
      2*(∑ i, d i^6)*t^6 * exp (-(diss d t/2)+1) := by
  have hh := difference (f := fun i => cos (d i*t))
    (g := fun i => exp (model (d i*t))) (v := fun i => damp (d i*t))
    (p := fun i => 2*(d i*t)^6) (fun _ => cos_damped _)
    (fun _ => by rw [abs_of_pos (exp_pos _)]; exact exp_le_exp.mpr (model_damped _))
    (fun _ => corrected _) (fun _ => damp_min _)
  rw [← exp_sum,model_total,diss_sum,← mul_sum] at hh
  simp only [mul_pow,← sum_mul] at hh
  rwa [signed_prod,mul_assoc 2]

theorem exp_gap (hx : 0 ≤ x) : 0 ≤ exp y - exp (y-x) ∧ exp y - exp (y-x) ≤ x*exp y := by
  refine ⟨sub_nonneg.mpr (exp_le_exp.mpr (by linarith)),?_⟩
  rw [sub_eq_add_neg y,exp_add]
  linarith only [mul_le_mul_of_nonneg_left (add_one_le_exp (-x)) (exp_pos y).le]

theorem Row.sixth (H : Row d B) (ht : |t| ≤ 1/2) :
    |cubeCos d t-exp (-(normSq d*t^2/2+fourth d*t^4/12))| ≤
      24*B^3*(t/B)^6 * exp (-((t/B)^2/4)) := by
  apply (approx d t).trans
  have he : exp (-(diss d t/2)+1) ≤ exp (-((t/B)^2/4))*3 := by
    rw [exp_add]
    exact mul_le_mul (exp_le_exp.mpr (by linarith only [H.center ht]))
      (by linarith only [exp_one_lt_d9]) (exp_pos _).le (exp_pos _).le
  have hp := H.pos
  have hh : 2*(∑ i, d i^6)*t^6 ≤ 8*B^3*(t/B)^6 := by
    field_simp
    linarith only [mul_le_mul_of_nonneg_right H.six (show 0 ≤ t^6 by positivity)]
  have hf : 0 ≤ ∑ i, d i^6 := sum_nonneg (fun _ _ => by positivity)
  apply le_trans (mul_le_mul hh he (exp_pos _).le (by positivity))
  exact le_of_eq (by ring)

end SmallCaps.QI


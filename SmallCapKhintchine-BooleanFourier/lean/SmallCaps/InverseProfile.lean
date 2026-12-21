import SmallCaps.InversePerturb

noncomputable section
namespace SmallCaps.QI
open Real Finset Filter Topology MeasureTheory
variable {n k j m : ℕ} {x y z t a b r h s u v B c : ℝ} {o : Bool} {A d e w : Vec n} {p : Fin n → ℤ}

open SmallCaps.Tilt

def profileLoss (o : Bool) (t : ℝ) := 4*QI.sign o*(rate o t-t^2/2)

theorem flat_moment (k : ℕ) : moment (equalRow k) = mAbs k/√(k:ℝ) := by
  have he (x : Cube k) : lin (equalRow k) x = (1/√(k:ℝ))*walk x := by
    simp [lin,equalRow,walk,mul_sum]
  simp only [moment,he,abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ 1/√(k:ℝ)),E_mul,mAbs]
  ring

theorem flat_deviation (hk : 0 < k) :
    mAbs k = (1+deviation (equalRow k)*(1/(k:ℝ)))*c₀*√(k:ℝ) := by
  rw [deviation,flat_moment,equalRow_fourth hk,div_mul_cancel₀ _ (by positivity)]
  have := c_bounds.2.2
  field_simp
  ring

theorem pert_expr (hk : 0 < k) (hp : parity o k) (ht : 0 ≤ t) (hu : t ≤ 1) :
    let x := 1/(k:ℝ)
    let d := deviation (equalRow k)
    moment (pert k t)/c₀ = (1+x*d)*(1+x*rate o t)/√(1+x*t^2) ∧
    fourth (pert k t) = x*(1+x*t^4)/(1+x*t^2)^2 := by
  intro x d
  have hc := c_bounds.2.2
  have h : rad k t * √(k:ℝ) = 1/√(1+x*t^2) := by
    unfold rad x
    rw [show 1+1/(k:ℝ)*t^2 = (k+t^2)/k by field_simp,
      sqrt_div (by positivity)]
    field_simp
  constructor
  · rw [pert_moment hk hp ht hu,flat_deviation hk,
      show rate o t/k=x*rate o t by unfold x; ring]
    rw [show 1+x*d=1+d*(1/(k:ℝ)) by unfold x; ring]
    rw [div_eq_mul_one_div _ (√_),← h]
    unfold d
    field_simp
  rw [pert_fourth,show rad k t^4=1/((k:ℝ)+t^2)^2 by
    unfold rad
    rw [show 4=2*2 by decide,pow_mul,div_pow,sq_sqrt (by positivity),one_pow,div_pow,one_pow]]
  unfold x
  field_simp

theorem correction_eq (hx : 0 < x) (d b t : ℝ) :
    let v := √(1+x*t^2)
    ((1+x*d)*(1+x*b)/v - 1)/(x*(1+x*t^4)/(1+x*t^2)^2) =
      (d+b+x*d*b-t^2/(v+1))*(1+x*t^2)^2 / ((1+x*t^4)*v) := by
  intro v
  have hv : 0 < v := by unfold v; positivity
  have he : v-1 = x*t^2/(v+1) := by
    rw [eq_div_iff (by positivity)]
    linarith only [show v^2=1+x*t^2 from sq_sqrt (by positivity)]
  rw [show (1+x*d)*(1+x*b)/v - 1 = x*(d+b+x*d*b-t^2/(v+1))/v by
    rw [div_sub_one hv.ne',div_left_inj' hv.ne']
    linear_combination -he]
  field_simp


theorem prof_limit (o : Bool) (ht : 0 ≤ t) (hu : t ≤ 1) :
    Tendsto (fun i => fourth (pert (widths o i) t)) atTop (𝓝 0) ∧
    Tendsto (fun i => endpointGap o (pert (widths o i) t)) atTop (𝓝 (profileLoss o t)) := by
  let x := fun i => 1/(widths o i:ℝ)
  let d := fun i => deviation (equalRow (widths o i))
  have hx : Tendsto x atTop (𝓝 0) := by
    simp only [x,one_div]
    exact (tendsto_natCast_atTop_atTop.comp (widths_tend o)).inv_tendsto_atTop
  have hp (i) : 0 < x i := by unfold x; have := widths_pos o i; positivity
  have hd : Tendsto d atTop (𝓝 (-QI.sign o/4)) := (endpoints_attained o).2.2
  have h2 : Tendsto (fun i => 1+x i*t^2) atTop (𝓝 1) := by
    simpa using (hx.mul_const (t^2)).const_add 1
  have h4 : Tendsto (fun i => 1+x i*t^4) atTop (𝓝 1) := by
    simpa using (hx.mul_const (t^4)).const_add 1
  have hs : Tendsto (fun i => √(1+x i*t^2)) atTop (𝓝 1) := by simpa using h2.sqrt
  have hh (i) := pert_expr (widths_pos o i) (widths_parity o i) ht hu
  constructor
  · have he := (hx.mul h4).div (h2.pow 2) (by norm_num)
    rw [zero_mul,zero_div] at he
    exact he.congr' (Eventually.of_forall fun i => (hh i).2.symm)
  have hl := ((hd.add_const (rate o t)).add ((hx.mul hd).mul_const (rate o t))).sub
    ((tendsto_const_nhds (x := t^2)).div (hs.add_const 1) (by norm_num))
  have he := (((hl.mul (h2.pow 2)).div (h4.mul hs) (by norm_num)).const_mul
    (4*QI.sign o)).const_add 1
  rw [show 1+4*QI.sign o*((-QI.sign o/4+rate o t+0*(-QI.sign o/4)*rate o t-t^2/(1+1))*1^2/
      (1*1)) = profileLoss o t by unfold profileLoss; linarith only [sign_sq o]] at he
  apply he.congr'
  filter_upwards with i
  rw [deviation_eq,deviation,(hh i).1,(hh i).2]
  exact congrArg (fun a => 1+4*QI.sign o*a)
    (correction_eq (hp i) (d i) (rate o t) t).symm


theorem pert_ratio (o : Bool) (t : ℝ) :
    Tendsto (fun i => fourth (pert (widths o i) t)/rad (widths o i) t^2)
      atTop (𝓝 1) := by
  have hx : Tendsto (fun i => 1/(widths o i:ℝ)) atTop (𝓝 0) := by
    simp only [one_div]
    exact (tendsto_natCast_atTop_atTop.comp (widths_tend o)).inv_tendsto_atTop
  have hh (a : ℝ) : Tendsto (fun i => 1+1/(widths o i:ℝ)*a) atTop (𝓝 1) := by
    simpa only [zero_mul,add_zero] using (hx.mul_const a).const_add 1
  have he := (hh (t^4)).div (hh (t^2)) (by norm_num)
  rw [div_one] at he
  apply he.congr'
  filter_upwards with i
  have hk := widths_pos o i
  rw [Pi.div_apply,pert_scale hk]
  field_simp

end SmallCaps.QI


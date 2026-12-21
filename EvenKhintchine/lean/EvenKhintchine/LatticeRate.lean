import EvenKhintchine.LatticeScale

noncomputable section
namespace EK.Lattice
open Real Set MeasureTheory
variable {m q u v : ℝ}

theorem loss_int (hm : 2 ≤ m) (q : ℝ) :
    IntervalIntegrable (fun t => loss m t q) volume 0 1 := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le zero_le_one]
  exact (continuousOn_const.sub ((continuousOn_const.sub
    (continuous_id'.continuousOn.div_const (m+1))).rpow_const
    (fun t ht => .inl (base_pos hm ht).ne'))).div_const q

theorem rate_bounds (hm : 2 ≤ m) (hq : 0 < q) (hu : q ≤ 1) :
    1/(4*(m+1)) ≤ rate m q ∧ rate m q ≤ 1/(4*m) := by
  have ht (k : ℝ) : IntervalIntegrable (fun t => t/(2*k)) volume (0:ℝ) 1 :=
    (continuous_id'.div_const _).intervalIntegrable _ _
  have he (k : ℝ) : (∫ t in (0:ℝ)..1, t/(2*k)) = 1/(4*k) := by
    rw [intervalIntegral.integral_div, integral_id]
    norm_num;ring
  rw [← he, ← he m]
  exact ⟨intervalIntegral.integral_mono_on zero_le_one (ht _) (loss_int hm q)
    (fun t h => (loss_bounds hm h hq hu).1),
    intervalIntegral.integral_mono_on zero_le_one (loss_int hm q) (ht _)
    (fun t h => (loss_bounds hm h hq hu).2)⟩

theorem rate_diff (hm : 2 ≤ m) (hu : 0 < u) (huv : u < v) :
    -(v-u)/(8*m^2) ≤ rate m v-rate m u := by
  have hi := (loss_int hm v).sub (loss_int hm u)
  have h := intervalIntegral.integral_mono_on zero_le_one
    (intervalIntegrable_const (c:=-(v-u)/(8*m^2))) hi (fun t ht => (loss_diff hm ht hu huv).1)
  rw [intervalIntegral.integral_sub (loss_int hm v) (loss_int hm u)] at h
  simpa [rate] using h

def lambda (m q : ℝ) := (m+1)*(1-(m/(m+1))^(r q))/r q

theorem rate_formula (hm : 2 ≤ m) (hq : 0 < q) :
    rate m q = (1-lambda m q)/q := by
  have hr : 0 < r q := by unfold r;positivity
  have hd (t : ℝ) (ht : t ∈ uIcc (0:ℝ) 1) :
      HasDerivAt (fun x => (x + (m+1)/r q * (1-x/(m+1))^(r q))/q) (loss m t q) t := by
    rw [uIcc_of_le zero_le_one] at ht
    have h := hasDerivAt_id' t
    have he := ((h.div_const (m+1)).const_sub 1).rpow_const (p:=r q) (.inl (base_pos hm ht).ne')
    convert! (h.add (he.const_mul ((m+1)/r q))).div_const q using 1
    rw [loss,show r q-1=q/2 by unfold r;ring]
    field_simp
    ring
  rw [rate, intervalIntegral.integral_eq_sub_of_hasDerivAt hd (loss_int hm q)]
  rw [show 1-1/(m+1)=m/(m+1) by field_simp;ring,lambda]
  simp only [zero_div,sub_zero,one_rpow,mul_one,zero_add]
  ring

theorem factor_diff (hu : 0 < u) (huv : u < v) (hv : v ≤ 1) :
    5/18*(v-u) ≤ (factor u)⁻¹ - (factor v)⁻¹ := by
  let f := fun q => (factor q)⁻¹
  let d := fun q => -(3/2+q)/(factor q)^2
  have hd (x : ℝ) (hx : 0 < x) : HasDerivAt f (d x) x := by
    have h := hasDerivAt_id' x
    have hh : HasDerivAt factor (3/2+x) x := by
      convert! (((h.div_const 2).const_add 1).mul (h.const_add 1)) using 1
      ring
    exact hh.inv (factor_pos hx).ne'
  obtain ⟨q,hq,he⟩ := exists_hasDerivAt_eq_slope f d huv
    (fun x hx => (hd x (hu.trans_le hx.1)).continuousAt.continuousWithinAt)
    (fun x hx => hd x (hu.trans hx.1))
  have hq0 := hu.trans hq.1
  have hq1 := hq.2.trans_le hv
  have h1 : factor q ≤ 3 := by unfold factor r;nlinarith
  have h2 : 5/6*factor q ≤ 3/2+q := by unfold factor r;nlinarith
  have h3 : d q ≤ -(5/18) := by
    unfold d
    rw [div_le_iff₀ (pow_pos (factor_pos hq0) 2)]
    nlinarith [mul_le_mul_of_nonneg_right h1 (factor_pos hq0).le]
  rw [he,div_le_iff₀ (sub_pos.mpr huv)] at h3
  unfold f at h3
  linarith only [h3]

theorem Z_diff (hm : 2 ≤ m) (hu : 0 < u) (huv : u < v) (hv : v ≤ 1) :
    5/54*(v-u) ≤ Z m u - Z m v := by
  have hlo := (loss_bounds hm (right_mem_Icc.mpr zero_le_one) (hu.trans huv) hv).1
  have h1 : 1/3 ≤ m*loss m 1 v := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hlo (by linarith : 0 ≤ m))
    field_simp;linarith
  have h2 := (loss_diff hm (right_mem_Icc.mpr zero_le_one) hu huv).2
  have h3 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ m)) (inv_pos.mpr (factor_pos hu)).le
  have h4 := mul_le_mul h1 (factor_diff hu huv hv)
    (by linarith : 0 ≤ 5/18*(v-u)) (by linarith)
  unfold Z
  rw [div_eq_mul_inv _ (factor u), div_eq_mul_inv _ (factor v)]
  linarith only [h3,h4]

theorem Z_small (hm : 2 ≤ m) (hq : 0 < q) (hu : q ≤ 1/64) :
    m/(12*(m+1))-Z m q+1/4 ≤ -(1/100) := by
  have h1 : factor q ≤ 33/32 := by unfold factor r;nlinarith
  have h2 := (loss_bounds hm (right_mem_Icc.mpr zero_le_one) hq (by linarith)).1
  have h3 := div_le_div₀ (show 0 ≤ m*loss m 1 q by have := (by positivity : 0 ≤ 1/(2*(m+1))).trans h2; positivity) (mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ m))
    (factor_pos hq) h1
  unfold Z
  apply le_trans (add_le_add_left (sub_le_sub_left h3 _) _)
  field_simp;linarith

end EK.Lattice

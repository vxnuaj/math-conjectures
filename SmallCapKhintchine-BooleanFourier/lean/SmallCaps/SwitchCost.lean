import SmallCaps.SwitchSlice

noncomputable section
namespace SmallCaps.Switch
open Real Finset Filter Topology MeasureTheory
variable {m n k j l : ℕ} {x y z t a b r h θ : ℝ}

def factor (t : ℝ) := (41/10)*(t+1/t)*φ t

theorem mesh_small (ht : 2 ≤ t) : mesh t ≤ 1/100 := by
  rw [mesh,show -4*t^2 = -(4*t^2) by ring,exp_neg,inv_eq_one_div]
  apply one_div_le_one_div_of_le (by norm_num)
  have hh : 8 ≤ 4*t^2 := by nlinarith
  linarith only [hh,exp_linear_eight hh]

theorem factor_mono : AntitoneOn factor (Set.Ici 2) := by
  have hd (x : ℝ) (hx : 2 ≤ x) :
      HasDerivAt factor (-(41/10)*(x^2+1/x^2)*φ x) x := by
    have hp : 0 < x := by linarith
    have d := hasDerivAt_id' x
    have he := ((d.fun_add ((hasDerivAt_const x (1:ℝ)).div d hp.ne')).const_mul (41/10)).fun_mul (φ_deriv x)
    convert he using 1 <;> try rfl
    simp only [Pi.div_apply]
    field_simp
    ring
  apply antitoneOn_of_deriv_nonpos (convex_Ici _)
  · exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
  · exact fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt
  intro x hx
  rw [(hd x (interior_subset hx)).deriv]
  exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
    (by norm_num) (by positivity)) (φ_pos _).le

theorem R_loss (ho : Odd m) (ht : 0 < t) :
    4*u (m+2)*φ t ≤ (t+1/t)*loss m t := by
  have hu := u_pos (show 0 < m+2 by omega)
  apply le_trans _ (mul_le_mul_of_nonneg_left (central_loss ho t)
    (by positivity : 0 ≤ t+1/t))
  have hs := second_pos t
  unfold second premium at hs
  field_simp
  linarith only [hs]

theorem R_sq (ho : Odd m) (ht : 2 ≤ t) :
    R m t ^ 2 ≤ factor t * u m * loss m t := by
  have hp : 0 < t := by linarith
  have hφ := φ_pos t
  have hu := u_pos ho.pos
  have hn := u_pos (show 0 < m+2 by omega)
  have hd := loss_pos ho t
  have hh : R m t ≤ (4*u (m+2)*φ t)*(100/99) := by
    apply (central_R ho hp).2.trans
    rw [div_le_iff₀ (sub_pos.mpr (mesh_lt hp))]
    linarith only [mul_le_mul_of_nonneg_left (mesh_small ht)
      (show 0 ≤ 4*u (m+2)*φ t by positivity)]
  have h1 := pow_le_pow_left₀ (R_positive _ _).le hh 2
  have h2 := mul_le_mul_of_nonneg_left (R_loss ho hp)
    (show 0 ≤ 4*u (m+2)*φ t by positivity)
  have h3 := mul_le_mul_of_nonneg_right (u_antitone_odd ho (odd_two ho) (by omega : m ≤ m+2))
    (show 0 ≤ (t+1/t)*φ t*loss m t by positivity)
  unfold factor
  rw [mul_pow] at h1
  linarith only [h1,h2,h3,show 0 ≤ (t+1/t)*u m*φ t*loss m t by positivity]

theorem density2 : 1/19 ≤ φ 2 ∧ φ 2 ≤ 1/18 := by
  have h1 : (5:ℝ)/2 ≤ √(2*π) := le_sqrt_of_sq_le (by linarith only [pi_gt_d2])
  have h2 : √(2*π) ≤ (251:ℝ)/100 :=
    (sqrt_le_iff.mpr ⟨by norm_num,by linarith only [pi_lt_d2]⟩)
  rw [φ,show -(2:ℝ)^2/2 = -((↑(2:ℕ):ℝ)*1) by norm_num,exp_neg,exp_nat_mul,
    inv_eq_one_div]
  constructor
  · field_simp
    linarith only [mul_le_mul (pow_le_pow_left₀ (exp_pos _).le exp_one_lt_d9.le 2)
      h2 (sqrt_nonneg _) (by positivity)]
  · field_simp
    linarith only [mul_le_mul (pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le 2)
      h1 (by norm_num) (by positivity)]


theorem density4 : 1/7600 ≤ φ 4 ∧ φ 4 ≤ 1/7400 := by
  have h1 : (5:ℝ)/2 ≤ √(2*π) := le_sqrt_of_sq_le (by linarith only [pi_gt_d2])
  have h2 : √(2*π) ≤ (251:ℝ)/100 :=
    (sqrt_le_iff.mpr ⟨by norm_num,by linarith only [pi_lt_d2]⟩)
  rw [φ,show -(4:ℝ)^2/2 = -((↑(8:ℕ):ℝ)*1) by norm_num,exp_neg,exp_nat_mul,
    inv_eq_one_div]
  constructor
  · field_simp
    linarith only [mul_le_mul (pow_le_pow_left₀ (exp_pos _).le exp_one_lt_d9.le 8)
      h2 (sqrt_nonneg _) (by positivity)]
  · field_simp
    linarith only [mul_le_mul (pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le 8)
      h1 (by norm_num) (by positivity)]


theorem at_two : 1/24 ≤ 1-response 2 ∧ factor 2 ≤ 3/5 := by
  constructor
  · apply le_trans _ (mills_lower _ (by norm_num))
    unfold millsTest
    linarith only [density2.1]
  · unfold factor
    linarith only [density2.2]

theorem at_four : 1/16500 ≤ 1-response 4 ∧ factor 4 ≤ 1/400 := by
  constructor
  · apply le_trans _ (mills_lower _ (by norm_num))
    unfold millsTest
    linarith only [density4.1]
  · unfold factor
    linarith only [density4.2]

end SmallCaps.Switch


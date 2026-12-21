import SmallCaps.SwitchSlope

noncomputable section
namespace SmallCaps.Switch
open Real Finset Filter Topology MeasureTheory
variable {m n k j l : ℕ} {x y z t a b r h θ : ℝ}

/-! Normal first and second excesses over a nonnegative threshold. -/
def premium (x : ℝ) := 2*φ x - x*(1-response x)
def second (x : ℝ) := 1-response x-x*premium x

theorem premium_deriv (x : ℝ) : HasDerivAt premium (response x-1) x := by
  have h := ((φ_deriv x).const_mul 2).fun_sub
    ((hasDerivAt_id' x).fun_mul ((response_deriv x).const_sub 1))
  convert h using 1 <;> try rfl
  ring

theorem second_deriv (x : ℝ) : HasDerivAt second (-2*premium x) x := by
  have h := ((response_deriv x).const_sub 1).fun_sub
    ((hasDerivAt_id' x).fun_mul (premium_deriv x))
  convert h using 1 <;> try rfl
  unfold premium
  ring

theorem premium_pos (hx : 0 ≤ x) : 0 < premium x := by
  have h : StrictAnti premium := strictAnti_of_deriv_neg fun y => by
    rw [(premium_deriv y).deriv]; exact sub_neg.mpr (response_lt _)
  apply lt_of_le_of_lt _ (h (lt_add_one x))
  have he := setIntegral_mono_on (φ_integrable.integrableOn.const_mul (x+1))
    φ_first.integrableOn (measurableSet_Ioi (a := x+1))
    (fun y hy => mul_le_mul_of_nonneg_right (Set.mem_Ioi.mp hy).le (φ_pos y).le)
  rw [integral_const_mul,φ_tail (by linarith),φ_first_tail] at he
  unfold premium
  linarith only [he]

theorem phi_limit : Tendsto φ atTop (𝓝 0) := by
  have h := tendsto_exp_neg_atTop_nhds_zero.comp
    ((tendsto_pow_atTop (show (2:ℕ) ≠ 0 by decide) (α := ℝ)).atTop_div_const
      (by norm_num : (0:ℝ)<2))
  unfold φ
  simpa only [Function.comp_def, neg_div, zero_div] using (h.div_const (√(2*π)))

theorem second_pos (x : ℝ) : 0 < second x := by
  let f := fun y => response y + 2*φ y*(y/(1+y^2))
  have hd (y : ℝ) : HasDerivAt f (4*φ y/(1+y^2)^2) y := by
    have d := hasDerivAt_id' y
    have he := (response_deriv y).fun_add (((φ_deriv y).const_mul 2).fun_mul
      (d.div ((d.fun_pow 2).const_add 1) (by positivity)))
    convert he using 1 <;> try rfl
    simp only [Pi.div_apply]
    field_simp
    ring
  have hm : StrictMono f := strictMono_of_deriv_pos fun y => by
    rw [(hd y).deriv]; have := φ_pos y; positivity
  have ht : f (x+1) ≤ 1 := by
    have hh : Tendsto (fun y => 1+2*φ y) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1:ℝ))).add (phi_limit.const_mul 2)
    apply le_of_tendsto_of_tendsto tendsto_const_nhds hh
    filter_upwards [eventually_ge_atTop (x+1)] with y hy
    apply (hm.monotone hy).trans
    have h : y/(1+y^2) ≤ 1 := (div_le_one (by positivity)).mpr (by nlinarith [sq_nonneg (y-1)])
    exact add_le_add (response_lt _).le
      (mul_le_of_le_one_right (mul_nonneg (by norm_num) (φ_pos _).le) h)
  have hf := (hm (lt_add_one x)).trans_le ht
  unfold f at hf
  field_simp at hf
  unfold second premium
  linarith only [hf]

end SmallCaps.Switch


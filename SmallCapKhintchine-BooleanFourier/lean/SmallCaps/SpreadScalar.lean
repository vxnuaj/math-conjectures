import SmallCaps.CallDimension

noncomputable section
namespace SmallCaps.Tilt
open Real Finset MeasureTheory
variable {n : ℕ} {a : Vec n} {t v x b r z : ℝ}


/-! Curvature of the cumulant loss as a function of the squared tilt.
Retain a multiple of the squared distance to the uniform magnitude. -/

theorem sinh_cosh_excess (hx : 0 ≤ x) : 2*x^3/3 ≤ sinh x*cosh x-x := by
  let f := fun y : ℝ => sinh y*cosh y-y-2*y^3/3
  have h (y : ℝ) : HasDerivAt f (2*(sinh y^2-y^2)) y := by
    have hi := hasDerivAt_id' y
    convert (((hasDerivAt_sinh y).fun_mul (hasDerivAt_cosh y)).fun_sub hi).fun_sub
      (((hi.fun_pow 3).const_mul 2).div_const 3) using 1 <;> try rfl
    norm_num
    linarith only [cosh_sq_sub_sinh_sq y]
  apply sub_nonneg.mp (from_zero (f := f) h (by simp [f]) _ hx)
  intro y hy
  exact mul_nonneg (by norm_num) (sub_nonneg.mpr
    (pow_le_pow_left₀ hy (self_le_sinh_iff.mpr hy) 2))

theorem steep_tanh (hx : 0 ≤ x) (hu : x ≤ 1) :
    x*variance x - tanh x ≤ -x^3/4 := by
  have hm : cosh x ≤ 8/5 := (cosh_rational (by nlinarith only [hx,hu])).trans
    (by nlinarith only [hx,hu])
  have hc := cosh_pos x
  rw [variance_eq,tanh_eq_sinh_div_cosh]
  field_simp
  linarith only [sinh_cosh_excess hx,
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc.le hm 2) (pow_nonneg hx 3),pow_nonneg hx 3]

theorem tanh_ratio (hx : 0 < x) (h : x ≤ b) : x*tanh b ≤ b*tanh x := by
  have hd (y : ℝ) (hy : y ∈ Set.Ici x) :
      HasDerivAt (fun y => tanh y/y) ((variance y*y-tanh y*1)/y^2) y :=
    (tanh_deriv y).fun_div (hasDerivAt_id' y) (hx.trans_le hy).ne'
  have hm : AntitoneOn (fun y => tanh y/y) (Set.Ici x) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _)
    · exact fun y hy => (hd y hy).continuousAt.continuousWithinAt
    · exact fun y hy => (hd y (interior_subset hy)).differentiableAt.differentiableWithinAt
    intro y hy
    have hh := interior_subset hy
    rw [(hd y hh).deriv]
    exact div_nonpos_of_nonpos_of_nonneg
      (by linarith only [variance_tanh (hx.trans_le hh).le]) (sq_nonneg _)
  have he := (div_le_div_iff₀ (hx.trans_le h) hx).mp (hm Set.self_mem_Ici h h)
  linarith only [he]

theorem steep_ratio (hx : 0 < x) (h : x ≤ b) (hb : b ≤ 1) :
    tanh b/b+b^2/8 ≤ tanh x/x+x^2/8 := by
  let f := fun y : ℝ => tanh y/y+y^2/8
  have hd (y : ℝ) (hy : y ∈ Set.Icc x b) :
      HasDerivAt f ((variance y*y-tanh y*1)/y^2+2*y/8) y := by
    have hi := hasDerivAt_id' y
    convert ((tanh_deriv y).fun_div hi (hx.trans_le hy.1).ne').fun_add
      ((hi.fun_pow 2).div_const 8) using 1 <;> try rfl
    norm_num
  have hm : AntitoneOn f (Set.Icc x b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · exact fun y hy => (hd y hy).continuousAt.continuousWithinAt
    · exact fun y hy => (hd y (interior_subset hy)).differentiableAt.differentiableWithinAt
    intro y hy
    have hh := interior_subset hy
    have hp := hx.trans_le hh.1
    rw [(hd y hh).deriv]
    field_simp
    linarith only [steep_tanh hp.le (hh.2.trans hb)]
  exact hm (Set.left_mem_Icc.mpr h) (Set.right_mem_Icc.mpr h) h

def tangentError (b x : ℝ) := loss x-loss b-(1-tanh b/b)/2*(x^2-b^2)

theorem tangent_deriv (b x : ℝ) :
    HasDerivAt (tangentError b) (x*(tanh b/b)-tanh x) x := by
  convert ((loss_deriv x).sub_const (loss b)).fun_sub
    ((((hasDerivAt_id' x).fun_pow 2).sub_const (b^2)).const_mul ((1-tanh b/b)/2)) using 1 <;> try rfl
  norm_num
  ring

theorem tangent_small (hb : 0 < b) (hb' : b ≤ 1) (hx : 0 ≤ x) (hu : x ≤ 1) :
    (x^2-b^2)^2/32 ≤ tangentError b x := by
  let f := fun x : ℝ => tangentError b x - (x^2-b^2)^2/32
  have hd (x : ℝ) : HasDerivAt f (x*(tanh b/b)-tanh x-x*(x^2-b^2)/8) x := by
    convert (tangent_deriv b x).fun_sub
      (((((hasDerivAt_id' x).fun_pow 2).sub_const (b^2)).fun_pow 2).div_const 32)
      using 1 <;> try rfl
    norm_num
    ring
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have hf : f b = 0 := by simp [f,tangentError]
  apply sub_nonneg.mp
  change 0 ≤ f x
  rw [← hf]
  rcases le_total b x with h|h
  · have hm : MonotoneOn f (Set.Icc b 1) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hc.continuousOn
        (fun y _ => (hd y).differentiableAt.differentiableWithinAt)
      intro y hy
      have hh := interior_subset hy
      have hp := hb.trans_le hh.1
      rw [(hd y).deriv]
      have he := mul_le_mul_of_nonneg_left (steep_ratio hb hh.1 hh.2) hp.le
      rw [mul_add,mul_div_cancel₀ _ hp.ne'] at he
      linarith only [he]
    exact hm (Set.left_mem_Icc.mpr hb') ⟨h,hu⟩ h
  have hm : AntitoneOn f (Set.Icc 0 b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hc.continuousOn
      (fun y _ => (hd y).differentiableAt.differentiableWithinAt)
    intro y hy
    have hh := interior_subset hy
    rw [(hd y).deriv]
    rcases hh.1.eq_or_lt with h₀|hp
    · simp [← h₀]
    have he := mul_le_mul_of_nonneg_left (steep_ratio hp hh.2 hb') hp.le
    rw [mul_add,mul_add,mul_div_cancel₀ _ hp.ne'] at he
    linarith only [he]
  exact hm ⟨hx,h⟩ (Set.right_mem_Icc.mpr hb.le) h


theorem tangent_large (hb : 0 < b) (hb' : b ≤ 1) (hx : 1 ≤ x) :
    (1-b^2)^2/32+(1-b^2)*(x^2-1)/16 ≤ tangentError b x := by
  let f := fun x : ℝ => tangentError b x - (1-b^2)*(x^2-1)/16
  have hd (x : ℝ) : HasDerivAt f (x*(tanh b/b)-tanh x-x*(1-b^2)/8) x := by
    convert (tangent_deriv b x).fun_sub
      (((((hasDerivAt_id' x).fun_pow 2).sub_const 1).const_mul (1-b^2)).div_const 16)
      using 1 <;> try rfl
    norm_num
    ring
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have hm : MonotoneOn f (Set.Ici 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _) hc.continuousOn
      (fun y _ => (hd y).differentiableAt.differentiableWithinAt)
    intro y hy
    have hh : 1 ≤ y := interior_subset hy
    rw [(hd y).deriv]
    have h := steep_ratio hb hb' le_rfl
    norm_num at h
    linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ y by linarith only [hh]),
      tanh_ratio (by norm_num : (0:ℝ) < 1) hh]
  have h := hm Set.self_mem_Ici hx hx
  have h' := tangent_small hb hb' (by norm_num : (0:ℝ) ≤ 1) le_rfl
  norm_num [f] at h h'
  linarith only [h,h']

theorem tangent_distance (hb : 0 < b) (hb' : b ≤ 1/2) (hx : 0 ≤ x) :
    b^2*(x-b)^2/32 ≤ tangentError b x := by
  have hu : b ≤ 1 := by linarith only [hb']
  rcases le_total x 1 with h|h
  · apply le_trans _ (tangent_small hb hu hx h)
    rw [sq_sub_sq,mul_pow]
    have hh := pow_le_pow_left₀ hb.le (le_add_of_nonneg_left hx : b ≤ x+b) 2
    linarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg (x-b))]
  apply le_trans _ (tangent_large hb hu h)
  have h₁ : (x-b)^2 ≤ x^2 := by nlinarith only [hb,h,hu]
  have h₂ : b^2 ≤ 1/4 := by nlinarith only [hb,hb']
  have h₃ : 1 ≤ x^2 := by nlinarith only [h]
  linarith only [mul_le_mul_of_nonneg_left h₁ (sq_nonneg b),mul_le_mul_of_nonneg_right h₂
    (sq_nonneg x),h₃,sq_nonneg (b^2)]

end SmallCaps.Tilt


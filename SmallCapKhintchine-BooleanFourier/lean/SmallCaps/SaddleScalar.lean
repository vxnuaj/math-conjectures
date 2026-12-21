import SmallCaps.TiltCube

noncomputable section
namespace SmallCaps.Tilt
open Real Finset MeasureTheory
variable {n : ℕ} {a : Vec n} {t v x b r z : ℝ}

/-! Scalar estimates used before taking the variance-weighted average. -/

theorem sinh_le_mul_cosh (hx : 0 ≤ x) : sinh x ≤ x*cosh x := by
  have h (y : ℝ) : HasDerivAt (fun z => z*cosh z - sinh z) (y*sinh y) y := by
    convert ((hasDerivAt_id' y).fun_mul (hasDerivAt_cosh y)).fun_sub
      (hasDerivAt_sinh y) using 1 <;> try rfl
    ring
  exact sub_nonneg.mp (from_zero (f := fun z => z*cosh z-sinh z) h (by simp)
    (fun y hy => mul_nonneg hy (sinh_nonneg_iff.mpr hy)) hx)

theorem tanh_le_self (hx : 0 ≤ x) : tanh x ≤ x := by
  rw [tanh_eq_sinh_div_cosh,div_le_iff₀ (cosh_pos x)]
  exact sinh_le_mul_cosh hx

theorem tanh_le_square (x : ℝ) : tanh x ^ 2 ≤ x^2 := by
  suffices ∀ z : ℝ, 0 ≤ z → tanh z ^ 2 ≤ z ^ 2 by
    rcases le_total 0 x with h|h
    · exact this _ h
    simpa using this _ (neg_nonneg.mpr h)
  intro z hz
  apply pow_le_pow_left₀ _ (tanh_le_self hz)
  rw [tanh_eq_sinh_div_cosh]
  exact div_nonneg (sinh_nonneg_iff.mpr hz) (cosh_pos _).le

theorem sinh_rational (hx : 0 ≤ x) : 3*x*cosh x ≤ (3+x^2)*sinh x := by
  have h (y : ℝ) : HasDerivAt (fun z => (3+z^2)*sinh z-3*z*cosh z)
      (y*(y*cosh y-sinh y)) y := by
    have h₁ := hasDerivAt_id' y
    convert ((((h₁.fun_pow 2).const_add 3).fun_mul (hasDerivAt_sinh y))).fun_sub
      ((h₁.const_mul 3).fun_mul (hasDerivAt_cosh y)) using 1 <;> try rfl
    norm_num
    ring
  exact sub_nonneg.mp (from_zero (f := fun z => (3+z^2)*sinh z-3*z*cosh z) h (by simp)
    (fun y hy => mul_nonneg hy (sub_nonneg.mpr (sinh_le_mul_cosh hy))) hx)

theorem tanh_rational (hx : 0 ≤ x) :
    x^3 * 5 ≤ (x-tanh x)*(15+6*x^2) := by
  have h (y : ℝ) : HasDerivAt
      (fun z => z*(15+z^2)*cosh z-(15+6*z^2)*sinh z)
      (y*((3+y^2)*sinh y-3*y*cosh y)) y := by
    have h₁ := hasDerivAt_id' y
    have h₂ := h₁.fun_pow 2
    convert ((h₁.fun_mul (h₂.const_add 15)).fun_mul (hasDerivAt_cosh y)).fun_sub
      (((h₂.const_mul 6).const_add 15).fun_mul (hasDerivAt_sinh y)) using 1 <;> try rfl
    norm_num
    ring
  have he := from_zero h (by simp)
    (fun y hy => mul_nonneg hy (sub_nonneg.mpr (sinh_rational hy))) hx
  rw [tanh_eq_sinh_div_cosh]
  have hp := cosh_pos x
  field_simp
  linarith only [he]

def denom (x : ℝ) := 12 + 16/5*x^2

theorem denom_pos (x : ℝ) : 0 < denom x := by unfold denom; positivity

theorem loss_rational (x : ℝ) : x^4 / denom x ≤ loss x := by
  suffices ∀ z : ℝ, 0 ≤ z → z^4 / denom z ≤ loss z by
    rcases le_total 0 x with h|h
    · exact this _ h
    simpa [denom,loss,show (-x)^4 = x^4 by ring] using this _ (neg_nonneg.mpr h)
  intro z hz
  let g := fun y => y - tanh y - ((4*y^3 * denom y - y^4*(32/5*y))/denom y^2)
  have h (y : ℝ) : HasDerivAt (fun u => loss u - u^4 / denom u) (g y) y := by
    have h₁ := hasDerivAt_id' y
    have hd : HasDerivAt denom (32/5*y) y := by
      convert ((h₁.fun_pow 2).const_mul (16/5)).const_add 12 using 1 <;> try rfl
      norm_num
      ring
    convert (loss_deriv y).fun_sub ((h₁.fun_pow 4).fun_div hd
      (denom_pos _).ne') using 1 <;> try rfl
    unfold g
    norm_num
  apply sub_nonneg.mp (from_zero (f := fun z => loss z-z^4/denom z) h (by simp [loss]) _ hz)
  intro y hy
  unfold g
  rw [sub_nonneg]
  apply le_trans _ ((div_le_iff₀ (by positivity : 0 < 15+6*y^2)).mpr (tanh_rational hy))
  unfold denom
  field_simp
  rw [← sub_nonneg]
  ring_nf
  positivity

theorem twice_cosh (hx : 0 ≤ x) : 2*(cosh x-1) ≤ x*sinh x := by
  have h (y : ℝ) : HasDerivAt (fun z => z*sinh z - 2*(cosh z-1))
      (y*cosh y-sinh y) y := by
    convert ((hasDerivAt_id' y).fun_mul (hasDerivAt_sinh y)).fun_sub
      (((hasDerivAt_cosh y).sub_const 1).const_mul 2) using 1 <;> try rfl
    ring
  exact sub_nonneg.mp (from_zero (f := fun z => z*sinh z-2*(cosh z-1)) h (by simp)
    (fun _ hy => sub_nonneg.mpr (sinh_le_mul_cosh hy)) hx)

theorem cosh_taylor_lower (x : ℝ) : 1+x^2/2 ≤ cosh x := by
  suffices ∀ z : ℝ, 0 ≤ z → 1+z^2/2 ≤ cosh z by
    rcases le_total 0 x with h|h
    · exact this _ h
    simpa using this _ (neg_nonneg.mpr h)
  intro z hz
  have h (y : ℝ) : HasDerivAt (fun v => cosh v - (1+v^2/2)) (sinh y - y) y := by
    convert (hasDerivAt_cosh y).fun_sub ((((hasDerivAt_id' y).fun_pow 2).div_const 2).const_add 1)
      using 1 <;> try rfl
    norm_num
  exact sub_nonneg.mp (from_zero (f := fun z => cosh z-(1+z^2/2)) h (by simp)
    (fun _ hy => sub_nonneg.mpr (self_le_sinh_iff.mpr hy)) hz)

theorem cosh_rational (hx : x^2 ≤ 5/3) : cosh x ≤ 1+3/5*x^2 := by
  suffices ∀ z : ℝ, 0 ≤ z → z^2 ≤ 5/3 → cosh z ≤ 1+3/5*z^2 by
    rcases le_total 0 x with h|h
    · exact this _ h hx
    simpa using this _ (neg_nonneg.mpr h) (by simpa)
  intro z hz hz'
  let F := fun y : ℝ => (y^2-12)*(cosh y-1)+6*y^2
  let g := fun y : ℝ => 2*y*(cosh y-1)+(y^2-12)*sinh y+12*y
  let d := fun y : ℝ => 4*y*sinh y + y^2*cosh y - 10*(cosh y-1)
  have hg (y : ℝ) : HasDerivAt g (d y) y := by
    have h₁ := hasDerivAt_id' y
    convert ((((h₁.const_mul 2).fun_mul ((hasDerivAt_cosh y).sub_const 1)).fun_add
      (((h₁.fun_pow 2).sub_const 12).fun_mul (hasDerivAt_sinh y))).fun_add
        (h₁.const_mul 12)) using 1 <;> try rfl
    unfold d
    norm_num
    ring
  have hF (y : ℝ) : HasDerivAt F (g y) y := by
    have h₁ := hasDerivAt_id' y
    convert (((h₁.fun_pow 2).sub_const 12).fun_mul
      ((hasDerivAt_cosh y).sub_const 1)).fun_add ((h₁.fun_pow 2).const_mul 6)
      using 1 <;> try rfl
    unfold g
    norm_num
    ring
  have h₀ (y : ℝ) (hy : 0 ≤ y) : 0 ≤ d y := by
    unfold d
    linarith only [twice_cosh hy,mul_le_mul_of_nonneg_left (sinh_le_mul_cosh hy) hy]
  have h := from_zero hF (by simp [F]) (fun _ h => from_zero hg (by simp [g]) h₀ h) hz
  unfold F at h
  linarith only [h,mul_le_mul_of_nonneg_right hz' (sub_nonneg.mpr (one_le_cosh z)),
    sq_nonneg z]

end SmallCaps.Tilt

import SmallCaps.SaddleBudget

noncomputable section
namespace SmallCaps.Tilt
open Real Finset MeasureTheory
variable {n : ℕ} {a : Vec n} {t v x b r z : ℝ}

variable {C : ℝ}

/-! The central cell estimate works with the weight retained.
Substitution on the cell absorbs a cosine and costs C = cosh(tb). -/

def squeeze (C b v : ℝ) := sin (b*v)/(b*C)
def cell (C b v : ℝ) := bell (squeeze C b v)
def modBell (t v : ℝ) := ‖weight t v‖ * bell v
def modMass (t : ℝ) := ∫ v, modBell t v

theorem modBell_nonneg (t v : ℝ) : 0 ≤ modBell t v :=
  mul_nonneg (norm_nonneg _) (bell_pos _).le

theorem modBell_int (ht : 0 < t) : Integrable (modBell t) := by
  have h := (normal_integrable ht).norm
  unfold modBell
  simpa only [norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (bell_pos _)] using h

theorem modMass_upper (ht : 0 < t) : modMass t ≤ mass0 := by
  rw [modMass,← bell_integral]
  apply integral_mono (modBell_int ht) bell_integrable
  exact fun x => mul_le_of_le_one_left (bell_pos _).le (weight_le ht x)

theorem modMass_lower (ht : 24/5 ≤ t) : 19/20 * mass0 ≤ modMass t := by
  have ht' : 0 < t := by linarith only [ht]
  have hi : Integrable (fun x => bell x - 1/20*(x^2 * bell x)) :=
    bell_integrable.sub (bell_sq_integrable.const_mul _)
  have h : (fun x => bell x - 1/20*(x^2 * bell x)) ≤ modBell t := by
    intro x
    have hw : 1 - x^2/20 ≤ ‖weight t x‖ := by
      rw [weight_norm,le_div_iff₀ (by positivity)]
      linarith only [mul_le_mul_of_nonneg_right (floor_sq ht) (sq_nonneg x),
        sq_nonneg (x^2), sq_nonneg x]
    unfold modBell
    linarith only [mul_le_mul_of_nonneg_right hw (bell_pos x).le]
  have hi' := integral_mono hi (modBell_int ht') h
  rw [integral_sub bell_integrable (bell_sq_integrable.const_mul _),integral_const_mul,
    bell_sq_integral,bell_integral,← modMass] at hi'
  linarith only [hi']

theorem gm_two_scale (hC : 0 < C) :
    (∫ x, gm 2 (2/(π^2*C^2)) x) ≤ 4*C^3*mass0 := by
  have h := gm_recur (by positivity : 0 < 2/(π^2*C^2)) 0
  rw [gm_zero,show π/(2/(π^2*C^2)) = (π*C/2)^2 * (2*π) by field_simp,
    sqrt_mul (sq_nonneg _),sqrt_sq (by positivity : 0 ≤ π*C/2),← mass0] at h
  have he : (∫ x, gm 2 (2/(π^2*C^2)) x) = (π/2)^3 * C^3 * mass0 := by
    norm_num at h
    field_simp at h
    linarith only [h]
  rw [he]
  have hp : (π/2)^3 ≤ 4 := (pow_le_pow_left₀ (by positivity)
    (by linarith only [pi_lt_d2] : π/2 ≤ 63/40) _).trans (by norm_num)
  gcongr
  exact mass0_pos.le

theorem squeeze_deriv (hb : 0 < b) (C x : ℝ) :
    HasDerivAt (squeeze C b) (cos (b*x)/C) x := by
  convert (((hasDerivAt_id' x).const_mul b).sin.div_const (b*C)) using 1 <;> try rfl
  by_cases h : C = 0
  · simp [h]
  field_simp

theorem squeeze_small (hb : 0 < b) (hC : 1 ≤ C) (v : ℝ) :
    |squeeze C b v| ≤ |v| := by
  have hp : 0 < C := by linarith
  rw [squeeze,abs_div,abs_of_pos (mul_pos hb hp),div_le_iff₀ (mul_pos hb hp)]
  have h := abs_sin_le_abs (x:=b*v)
  rw [abs_mul,abs_of_pos hb] at h
  linarith only [h,mul_le_mul_of_nonneg_left hC (mul_nonneg hb.le (abs_nonneg v))]

theorem cell_point (hb : 0 < b) (hC : 1 ≤ C)
    (hv : v ∈ Set.Icc (-edge b 0) (edge b 0)) (f : ℝ → ℝ)
    (hf : ∀ y, 0 ≤ f y) (hu : ∀ y, f y ≤ 1)
    (hm : ∀ u v, |u| ≤ |v| → f v ≤ f u) :
    f v * cell C b v ≤ C*((fun y => f y * bell y) (squeeze C b v) * (cos (b*v) / C)) +
      b^2/2 * gm 2 (2/(π^2*C^2)) v := by
  have hp : 0 < C := by linarith
  have hx : |b*v| ≤ π/2 := by
    rw [abs_mul,abs_of_pos hb,mul_comm,← le_div_iff₀ hb]
    rw [show π/2/b = edge b 0 by unfold edge; push_cast; ring]
    exact abs_le.mpr hv
  have hc : 0 ≤ cos (b*v) := cos_nonneg_of_mem_Icc (abs_le.mp hx)
  have h : cell C b v ≤ exp (-(2/(π^2*C^2))*v^2) := by
    have he := pow_le_pow_left₀ (by positivity) (mul_abs_le_abs_sin hx) 2
    rw [mul_pow,div_pow,sq_abs,sq_abs,mul_pow] at he
    unfold cell bell squeeze
    apply exp_le_exp.mpr
    field_simp at he ⊢
    linarith only [he]
  have h₁ : cos (b*v) * (f v * cell C b v) ≤
      C * (f (squeeze C b v) * bell (squeeze C b v) * (cos (b*v)/C)) := by
    apply le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (hm _ _ (squeeze_small hb hC v)) (bell_pos _).le) hc)
    exact le_of_eq (by field_simp)
  have h₂ : (1-cos (b*v))*(f v * cell C b v) ≤ b^2/2 * gm 2 (2/(π^2*C^2)) v := by
    have hu' := (mul_le_of_le_one_left (bell_pos _).le (hu v)).trans h
    have h' : 1-cos (b*v) ≤ (b*v)^2/2 := by linarith only [one_sub_sq_div_two_le_cos (x:=b*v)]
    apply (mul_le_mul h' hu' (mul_nonneg (hf v) (bell_pos _).le) (by positivity)).trans
    unfold gm
    exact le_of_eq (by ring)
  dsimp only
  linarith only [h₁,h₂]

theorem cell_integral (hb : 0 < b) (hC : 1 ≤ C) (f : ℝ → ℝ)
    (hc : Continuous f) (hf : ∀ y, 0 ≤ f y) (hu : ∀ y, f y ≤ 1)
    (hm : ∀ u v, |u| ≤ |v| → f v ≤ f u)
    (hi : Integrable (fun y => f y * bell y)) :
    (∫ v in -edge b 0..edge b 0, f v * cell C b v) ≤
      C*(∫ v, f v * bell v) + 2*b^2*C^3*mass0 := by
  have hp : 0 < C := by linarith
  let g := fun y => f y * bell y
  have hg : Continuous g := by unfold g bell; fun_prop
  let w := fun v => (g ∘ squeeze C b) v * (cos (b*v)/C)
  have hw : Continuous w := by unfold w squeeze; fun_prop
  let d := 2/(π^2*C^2)
  have hd : 0 < d := by unfold d; positivity
  have hg' : Continuous (gm 2 d) := by unfold gm; fun_prop
  have he := neg_le_self (edge_pos hb 0).le
  have h₁ := intervalIntegral.integral_mono_on (μ := volume) he
    (f := fun v => f v * cell C b v) (g := fun v => C*w v + b^2/2 * gm 2 d v)
    (Continuous.intervalIntegrable (by unfold cell bell squeeze; fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _) (fun v hv => cell_point hb hC hv f hf hu hm)
  rw [intervalIntegral.integral_add
    ((show Continuous (fun v => C*w v) by fun_prop).intervalIntegrable _ _)
    ((show Continuous (fun v => b^2/2*gm 2 d v) by fun_prop).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at h₁
  have h₂ : (∫ v in -edge b 0..edge b 0, w v) ≤ ∫ v, g v := by
    unfold w
    rw [intervalIntegral.integral_comp_mul_deriv (fun x _ => squeeze_deriv hb C x)
      (Continuous.continuousOn (by fun_prop)) hg]
    apply full_bound _ hi (fun y => mul_nonneg (hf y) (bell_pos _).le)
    have ha : b*edge b 0 = π/2 := by unfold edge; push_cast; field_simp; norm_num
    rw [squeeze,squeeze,mul_neg,ha,sin_neg,sin_pi_div_two]
    exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  have h₃ := (full_bound he (gm_integrable hd 2) (fun y => by unfold gm; positivity)).trans
    (gm_two_scale hp)
  unfold g at h₂
  exact h₁.trans ((add_le_add (mul_le_mul_of_nonneg_left h₂ hp.le)
    (mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ b^2/2))).trans (le_of_eq (by ring)))

end SmallCaps.Tilt

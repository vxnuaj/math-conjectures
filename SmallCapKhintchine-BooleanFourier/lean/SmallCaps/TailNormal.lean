import SmallCaps.TailWeight

noncomputable section
namespace SmallCaps.GV
open Real Finset MeasureTheory Filter Topology
variable {x y t v u α b : ℝ} {n : ℕ}
open SmallCaps.Tilt
open Complex (I)
variable {h : ℝ} {a : Vec n}

def gaussTail (t : ℝ) := (1-response t)/2
def mills (t : ℝ) := modMass t / mass0
def scaleTail (t : ℝ) := 2*π*t*exp (t^2/2)

theorem tail_pos (t : ℝ) : 0 < gaussTail t := by
  unfold gaussTail
  linarith only [response_lt t]

theorem scaleTail_pos (ht : 0 < t) : 0 < scaleTail t := by unfold scaleTail; positivity

theorem scaleTail_phi (t : ℝ) : scaleTail t * φ t = t * mass0 := by
  have he : exp (t^2/2)*exp (-(t^2)/2) = 1 := by
    rw [← exp_add,show t^2/2+ -(t^2)/2=0 by ring,exp_zero]
  unfold scaleTail φ
  rw [← mass0]
  have hm := mass0_pos
  field_simp
  rw [mass0_sq]
  rw [neg_div] at he
  linear_combination (2*π*t)*he

theorem mod_deriv (ht : 0 < t) (v : ℝ) :
    HasDerivAt (fun x => x * ‖weight t x‖) (weight t v).re v := by
  have hd := hasDerivAt_id' v
  simp_rw [weight_norm]
  convert hd.fun_mul ((hasDerivAt_const v (t^2)).fun_div ((hd.fun_pow 2).const_add (t^2))
    (by dsimp; positivity)) using 1 <;> try rfl
  rw [weight,sq,Complex.mul_re,Complex.div_re,Complex.div_im,ray_re,ray_im,
    Complex.ofReal_re,Complex.ofReal_im,← Complex.sq_norm,ray_norm]
  push_cast
  field_simp
  ring

theorem mod_identity (ht : 0 < t) :
    normalIntegral t = t^2 * (mass0 - modMass t) := by
  let f := fun x => x * ‖weight t x‖
  let df := fun x => (weight t x).re
  let dg := fun x => -x * bell x
  have hd (x : ℝ) : HasDerivAt bell (dg x) x := by
    convert (((((hasDerivAt_id' x).fun_pow 2).div_const 2)).neg).exp using 1 <;> try rfl
    unfold dg bell
    norm_num
    ring
  have he (x : ℝ) : f x * dg x = -(t^2) * (bell x - modBell t x) := by
    unfold f dg modBell
    rw [weight_norm]
    field_simp
    ring
  have hi : Integrable (f * dg) := by
    rw [show f * dg = fun x => -(t^2) * (bell x - modBell t x) by funext x; exact he x]
    exact (bell_integrable.sub (modBell_int ht)).const_mul _
  have hj : Integrable (df * bell) := normal_re_integrable ht
  have hk : Integrable (f * bell) := by
    have ha : Integrable (fun x => x*bell x) := by
      have hx := gm_integrable (by norm_num : (0:ℝ) < 1/2) 1
      unfold gm at hx
      simpa only [pow_one,bell_eq] using hx
    have hw := weight_cont ht
    apply (ha.norm.mono' (by unfold f; rw [bell_eq]; fun_prop))
    apply Eventually.of_forall
    intro x
    simp only [Pi.mul_apply,f,norm_mul,norm_norm]
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (norm_nonneg _) (weight_le ht _)) (norm_nonneg _)
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun x _ => mod_deriv ht x) (fun x _ => hd x) hi hj hk
  change (∫ x, f x * dg x) = -∫ x, df x * bell x at h
  simp_rw [he] at h
  rw [integral_const_mul,integral_sub bell_integrable (modBell_int ht),
    bell_integral,← modMass] at h
  change (∫ x, df x * bell x) = _
  linarith only [h]

theorem mod_tail (ht : 0 < t) : scaleTail t * gaussTail t = modMass t := by
  have hi := mod_identity ht
  rw [normal_identity ht,normal_call ht.le,show scale t = t * scaleTail t by
    unfold scale scaleTail; ring,← gaussTail] at hi
  apply mul_left_cancel₀ (pow_ne_zero 2 ht.ne')
  linarith only [hi,congrArg (fun x => t*x) (scaleTail_phi t)]

theorem normal_cap (ht : 0 < t) : normalIntegral t ≤ mass0 := by
  rw [normalIntegral,← bell_integral]
  apply integral_mono (normal_re_integrable ht) bell_integrable
  exact fun x => mul_le_of_le_one_left (bell_pos _).le
    ((Complex.re_le_norm _).trans (weight_le ht _))

theorem mills_eq (ht : 0 < t) : mills t = t*gaussTail t/φ t := by
  rw [mills,← mod_tail ht,div_eq_div_iff mass0_pos.ne' (φ_pos _).ne']
  linear_combination gaussTail t * scaleTail_phi t

theorem mills_bounds (ht : 0 < t) :
    1 - 1/t^2 ≤ mills t ∧ mills t ≤ 1 - 1/t^2 + 3/t^4 ∧ mills t ≤ 1 := by
  have hu := normal_cap ht
  have hl := normalIntegral_lower ht
  rw [mod_identity ht] at hu hl
  refine ⟨?_,?_,(div_le_one mass0_pos).mpr (modMass_upper ht)⟩
  · rw [mills,le_div_iff₀ mass0_pos]
    field_simp
    linarith only [hu]
  rw [mills,div_le_iff₀ mass0_pos]
  field_simp at hl ⊢
  linarith only [hl]

end SmallCaps.GV


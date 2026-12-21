import SmallCaps.TiltTail

noncomputable section
namespace SmallCaps.Tilt
open Real Finset MeasureTheory
variable {n : ℕ} {a : Vec n} {t v x : ℝ}

open Complex (I)

def mass0 := √(2*π)
theorem mass0_pos : 0 < mass0 := by unfold mass0; positivity
theorem mass0_sq : mass0^2 = 2*π := sq_sqrt (by positivity)

def gm (k : ℕ) (b v : ℝ) := v^k * exp (-b*v^2)

theorem gm_integrable {b : ℝ} (hb : 0 < b) (k : ℕ) : Integrable (gm k b) := by
  unfold gm
  simpa only [Real.rpow_natCast] using integrable_rpow_mul_exp_neg_mul_sq hb
    (show -1 < (k:ℝ) by linarith [Nat.cast_nonneg (α := ℝ) k])

theorem gm_zero (b : ℝ) : (∫ x, gm 0 b x) = √(π/b) := by
  simp only [gm,pow_zero,one_mul]
  exact integral_gaussian b

theorem gm_recur {b : ℝ} (hb : 0 < b) (k : ℕ) :
    2*b*(∫ x, gm (k+2) b x) = (k+1)*(∫ x, gm k b x) := by
  let u := fun x : ℝ => x^(k+1)
  let du := fun x : ℝ => (k+1)*x^k
  let g := fun x : ℝ => exp (-b*x^2)
  let dg := fun x : ℝ => -(2*b)*x*g x
  have hu (x : ℝ) : HasDerivAt u (du x) x := by
    simpa [u,du] using (hasDerivAt_id' x).fun_pow (k+1)
  have hg (x : ℝ) : HasDerivAt g (dg x) x := by
    convert (((hasDerivAt_id' x).fun_pow 2).const_mul (-b)).exp using 1
    unfold dg g
    norm_num
    ring
  have h₁ (x : ℝ) : u x * dg x = -(2*b) * gm (k+2) b x := by
    unfold u dg g gm
    rw [pow_succ _ (k+1)]
    ring
  have h₂ (x : ℝ) : du x * g x = (k+1)*gm k b x := by unfold du g gm; ring
  have hi : Integrable (u * dg) := by
    rw [show u * dg = fun x => -(2*b)*gm (k+2) b x by funext x; exact h₁ x]
    exact (gm_integrable hb _).const_mul _
  have hj : Integrable (du * g) := by
    rw [show du * g = fun x => (k+1)*gm k b x by funext x; exact h₂ x]
    exact (gm_integrable hb _).const_mul _
  have hk : Integrable (u * g) := gm_integrable hb (k+1)
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun x _ => hu x) (fun x _ => hg x) hi hj hk
  simp_rw [h₁,h₂,integral_const_mul] at h
  linarith only [h]

theorem bell_eq : bell = fun x => exp (-(1/2)*x^2) := by
  funext x
  rw [bell]
  congr 1
  ring

theorem bell_integrable : Integrable bell := by
  rw [bell_eq]
  exact integrable_exp_neg_mul_sq (by norm_num)

theorem bell_integral : (∫ x, bell x) = mass0 := by
  rw [bell_eq,integral_gaussian,mass0,show π/(1/2) = 2*π by ring]

theorem bell_sq_integrable : Integrable (fun x => x^2 * bell x) := by
  rw [bell_eq]
  exact gm_integrable (by norm_num : (0:ℝ) < 1/2) 2

theorem bell_sq_integral : (∫ x, x^2*bell x) = mass0 := by
  rw [bell_eq]
  change (∫ x, gm 2 (1/2) x) = _
  have h := gm_recur (by norm_num : (0:ℝ) < 1/2) 0
  rw [gm_zero,show π/(1/2) = 2*π by ring,← mass0] at h
  norm_num at h
  exact h

theorem wide_integral : (∫ v : ℝ, exp (-(1/8)*v^2)) = 2*mass0 := by
  rw [integral_gaussian]
  apply (sq_eq_sq₀ (by positivity) (mul_nonneg (by norm_num) mass0_pos.le)).mp
  rw [sq_sqrt (by positivity),mul_pow,mass0_sq]
  ring

theorem wide_moment : (∫ v, gm 2 (1/8) v) = 8*mass0 := by
  have h := gm_recur (by norm_num : (0:ℝ)<1/8) 0
  have h₀ : (∫ v, gm 0 (1/8) v) = 2*mass0 := by simpa [gm] using wide_integral
  norm_num at h
  linarith only [h,h₀]

theorem central_moments :
    (∫ v, gm 2 (3/10) v) ≤ 13/6*mass0 ∧ (∫ v, gm 4 (3/10) v) ≤ 65/6*mass0 := by
  have h := gm_recur (by norm_num : (0:ℝ)<3/10) 0
  have h' := gm_recur (by norm_num : (0:ℝ)<3/10) 2
  have h₀ : (∫ v, gm 0 (3/10) v) ≤ 13/10*mass0 := by
    rw [gm_zero]
    apply le_of_sq_le_sq _ (mul_nonneg (by norm_num) mass0_pos.le)
    rw [sq_sqrt (by positivity),mul_pow,mass0_sq]
    linarith only [pi_pos]
  norm_num at h h'
  constructor <;> linarith only [h,h',h₀]


theorem central_eq (a : Vec n) (t v : ℝ) :
    centralCost a t v = (3/4*lost a t)*gm 2 (3/10) v + (3/8*fourth a)*gm 4 (3/10) v +
      (8*deficit a t/t^2)*(v^2*bell v) := by
  unfold centralCost gm
  ring

theorem central_integrable (a : Vec n) (t : ℝ) : Integrable (centralCost a t) := by
  rw [funext (central_eq a t)]
  have h := gm_integrable (by norm_num : (0:ℝ) < 3/10)
  exact (((h _).const_mul _).add ((h _).const_mul _)).add (bell_sq_integrable.const_mul _)

theorem central_integral (ht : 10 ≤ t) (hr : lost a t ≤ 1/3) :
    (∫ v, centralCost a t v) ≤ (31/10*lost a t + 8*deficit a t/t^2)*mass0 := by
  have h := gm_integrable (by norm_num : (0:ℝ) < 3/10)
  have hi := (h 2).const_mul (3/4*lost a t)
  have hj := (h 4).const_mul (3/8*fourth a)
  have hij : Integrable (fun v => (3/4*lost a t)*gm 2 (3/10) v +
      (3/8*fourth a)*gm 4 (3/10) v) := hi.add hj
  simp_rw [central_eq]
  rw [integral_add hij (bell_sq_integrable.const_mul _),integral_add hi hj,
    integral_const_mul,integral_const_mul,integral_const_mul,bell_sq_integral]
  have h₁ := mul_le_mul_of_nonneg_left central_moments.1 (lost_nonneg a t)
  have h₂ := mul_le_mul_of_nonneg_left central_moments.2 (show 0 ≤ fourth a by unfold fourth; positivity)
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_right (fourth_bound ht hr) mass0_pos.le,
    mul_nonneg (lost_nonneg a t) mass0_pos.le]

theorem full_bound {f : ℝ → ℝ} {x y : ℝ} (h : x ≤ y) (hi : Integrable f)
    (hf : ∀ z, 0 ≤ f z) : (∫ z in x..y, f z) ≤ ∫ z, f z := by
  rw [intervalIntegral.integral_of_le h]
  exact setIntegral_le_integral hi (Filter.Eventually.of_forall hf)

end SmallCaps.Tilt


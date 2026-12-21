import SmallCaps.SaddleWave

noncomputable section
namespace SmallCaps.Tilt
open Real Finset MeasureTheory
variable {n : ℕ} {a : Vec n} {t v x b r z : ℝ}

/-! Insert the exponential loss before Jensen. The averaging weights
are precisely the original variance contributions, including zeros. -/

def atomLog (t b v : ℝ) := -debt t |b| - (squeeze (cosh (t*|b|)) |b| v)^2/2

theorem atom_identity (t b v : ℝ) :
    b^2 * atomLog t b v = damping (t*b) (b*v) - loss (t*b) := by
  have hp (u : ℝ) (hu : 0 < u) :
      u^2 * atomLog t u v = damping (t*u) (u*v) - loss (t*u) := by
    unfold atomLog debt squeeze damping
    rw [variance_eq,abs_of_pos hu]
    have hc := cosh_pos (t*u)
    field_simp
    ring
  rcases lt_trichotomy 0 b with h|h|h
  · exact hp b h
  · subst b
    simp [loss,damping]
  have hh := hp (-b) (neg_pos.mpr h)
  simpa only [atomLog,abs_neg,neg_sq,damping,loss,mul_neg,neg_mul,tanh_neg,variance,sin_neg,
    cosh_neg] using hh

theorem atom_sum (ha : normSq a = 1) (t v : ℝ) :
    ‖weight t v‖ * (exp (-deficit a t) * ‖psi a t v‖) ≤
      ∑ i, a i^2 * (exp (-debt t |a i|) * wave (cosh (t*|a i|)) t |a i| v) := by
  have hj := jensen_exp (fun i => a i^2) (fun i => atomLog t (a i) v)
    (fun i => sq_nonneg _) ha
  simp only [atom_identity,sum_sub_distrib] at hj
  change exp (decay a t v - deficit a t) ≤ _ at hj
  have hh := mul_le_mul_of_nonneg_left (psi_bound a t v) (exp_pos (-deficit a t)).le
  rw [← exp_add,add_comm,← sub_eq_add_neg] at hh
  apply (mul_le_mul_of_nonneg_left (hh.trans hj) (norm_nonneg (weight t v))).trans
  rw [mul_sum]
  apply le_of_eq
  apply sum_congr rfl
  intro i _
  rw [atomLog,sub_eq_add_neg,exp_add,wave,cell,bell]
  ring

def modProduct (a : Vec n) (t v : ℝ) :=
  ‖weight t v‖ * (exp (-deficit a t) * ‖psi a t v‖)

theorem modProduct_int (ht : 0 < t) (a : Vec n) : Integrable (modProduct a t) := by
  have hh := (tilted_integrable ht a).norm.const_mul (exp (-deficit a t))
  have he : modProduct a t = fun v =>
      exp (-deficit a t) * ‖weight t v * psi a t v‖ := by
    funext v
    rw [modProduct,norm_mul]
    ring
  rw [he]
  exact hh

theorem saddle_average (ht : 24/5 ≤ t) (ha : normSq a = 1) :
    (∫ v, modProduct a t v) ≤ modMass t - 11/50 * lost a t * mass0 := by
  have ht' : 0 < t := by linarith only [ht]
  let H := fun (i : Fin n) v => a i^2 * (exp (-debt t |a i|) * wave (cosh (t*|a i|)) t |a i| v)
  have hi (i : Fin n) (_ : i ∈ univ) : Integrable (H i) :=
    ((wave_int ht' _ _).const_mul _).const_mul _
  have h := integral_mono (modProduct_int ht' a) (integrable_finsetSum _ hi) (atom_sum ha t)
  rw [integral_finsetSum _ hi] at h
  apply h.trans
  have he : modMass t - 11/50 * lost a t * mass0 =
      ∑ i, a i^2 * (modMass t - 11/50*tanh (t*a i)^2 * mass0) := by
    simp only [mul_sub,sum_sub_distrib]
    rw [← sum_mul,← normSq,ha,one_mul]
    rw [lost,mul_sum,sum_mul]
    congr 1
    apply sum_congr rfl
    intro i _
    ring
  rw [he]
  apply sum_le_sum
  intro i _
  unfold H
  rw [integral_const_mul,integral_const_mul]
  by_cases h₀ : a i = 0
  · simp [h₀]
  have he' : tanh (t*a i)^2 = tanh (t*|a i|)^2 := by
    rcases le_total 0 (a i) with h'|h'
    · rw [abs_of_nonneg h']
    rw [abs_of_nonpos h',mul_neg,tanh_neg,neg_sq]
  rw [he']
  exact mul_le_mul_of_nonneg_left (compensated_wave ht (abs_pos.mpr h₀)) (sq_nonneg _)

end SmallCaps.Tilt

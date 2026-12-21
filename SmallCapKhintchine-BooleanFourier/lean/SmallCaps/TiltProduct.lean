import SmallCaps.TiltFactor

noncomputable section
namespace SmallCaps.Tilt
open Real Finset MeasureTheory
variable {n : ℕ} {a : Vec n} {t v x : ℝ}

open Complex (I)

/-! Product comparison at bounded frequencies. -/

theorem prod_diff {f g : Fin n → ℂ} {p d : Vec n} {e : ℝ}
    (hf : ∀ i, ‖f i‖ ≤ exp (d i)) (hg : ∀ i, ‖g i‖ ≤ exp (d i))
    (hp : ∀ i, ‖f i - g i‖ ≤ p i) (hd : ∀ i, -e ≤ d i) (s : Finset (Fin n)) :
    ‖(∏ i ∈ s, f i) - ∏ i ∈ s, g i‖ ≤ (∑ i ∈ s, p i)*exp ((∑ i ∈ s, d i)+e) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi,prod_insert hi,sum_insert hi,sum_insert hi]
    have hF : ‖∏ j ∈ s, f j‖ ≤ exp (d i + ∑ j ∈ s, d j + e) := by
      rw [norm_prod]
      apply (prod_le_prod (fun j _ => norm_nonneg _) (fun j _ => hf j)).trans
      rw [← exp_sum]
      exact exp_le_exp.mpr (by linarith only [hd i])
    rw [show f i * ∏ j ∈ s, f j - g i * ∏ j ∈ s, g j =
      (f i-g i) * (∏ j ∈ s, f j) + g i * ((∏ j ∈ s, f j) - ∏ j ∈ s, g j) by ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul,add_mul]
    apply add_le_add (mul_le_mul (hp i) hF (norm_nonneg _) ((norm_nonneg _).trans (hp i)))
    apply (mul_le_mul (hg i) ih (norm_nonneg _) (exp_pos _).le).trans
    rw [add_assoc,exp_add (d i)]
    exact le_of_eq (by ring)

def psi (a : Vec n) (t v : ℝ) : ℂ :=
  rot (-(t*v)) * ∏ i, factor (t*a i) (a i*v)

def decay (a : Vec n) (t v : ℝ) := ∑ i, damping (t*a i) (a i*v)

theorem psi_bound (a : Vec n) (t v : ℝ) : ‖psi a t v‖ ≤ exp (decay a t v) := by
  rw [psi,norm_mul,rot_norm,one_mul,norm_prod,decay,exp_sum]
  exact prod_le_prod (fun _ _ => norm_nonneg _) (fun _ _ => factor_bound _ _)

theorem psi_le (a : Vec n) (t v : ℝ) : ‖psi a t v‖ ≤ 1 :=
  (psi_bound a t v).trans (exp_le_one_iff.mpr (sum_nonpos fun _ _ => damping_nonpos _ _))

theorem decay_le (a : Vec n) (t v : ℝ) :
    decay a t v ≤ -(retained a t * v^2/2) + weightedFourth a t*v^4/6 := by
  unfold decay retained weightedFourth
  rw [sum_mul,sum_div,← sum_neg_distrib,sum_mul,sum_div,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  unfold damping power
  linarith only [mul_le_mul_of_nonneg_left (sin_sq_lower (a i*v)) (variance_pos (t*a i)).le]

theorem decay_central (ha : normSq a = 1) (ht : 10 ≤ t) (hr : lost a t ≤ 1/3)
    (hv : lost a t*v^2 ≤ t^2/6) :
    decay a t v + v^2/200 ≤ -(3/10)*v^2 := by
  have h := decay_le a t v
  rw [retained_eq ha] at h
  have hq : weightedFourth a t * v^2 ≤ 1/6 := by
    apply le_of_mul_le_mul_left _ (show 0 < t^2 by nlinarith only [ht])
    linarith only [hv,mul_le_mul_of_nonneg_right (weightedFourth_le a t) (sq_nonneg v)]
  linarith only [h,mul_le_mul_of_nonneg_right hq (sq_nonneg v),
    mul_le_mul_of_nonneg_right hr (sq_nonneg v),sq_nonneg v]

theorem damping_min (a : Vec n) (ht : 10 ≤ t) (v : ℝ) (i : Fin n) :
    -(v^2/200) ≤ damping (t*a i) (a i*v) := by
  have h := mul_le_mul_of_nonneg_left (sin_sq_le_sq (x := a i*v)) (variance_pos (t*a i)).le
  have hf := power_le a ht i
  unfold power at hf
  unfold damping
  linarith only [h,mul_le_mul_of_nonneg_right hf (sq_nonneg v)]

theorem price_sum (a : Vec n) (t v : ℝ) :
    (∑ i, price (t*a i) (a i*v)) = 3/4*lost a t*v^2+3/8*fourth a*v^4 := by
  unfold lost fourth
  rw [mul_sum,sum_mul,mul_sum,sum_mul,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  unfold price
  ring

theorem rot_sum (f : Vec n) : (∏ i, rot (f i)) = rot (∑ i, f i) := by
  simp only [rot,Complex.ofReal_sum,sum_mul,Complex.exp_sum]

theorem bell_prod (ha : normSq a = 1) (v : ℝ) : (∏ i, bell (a i*v)) = bell v := by
  unfold normSq at ha
  simp only [bell,mul_pow,← exp_sum,sum_neg_distrib,← sum_div,← sum_mul,ha,one_mul]

theorem shifted_base (ha : normSq a = 1) (ht : 0 < t) (v : ℝ) :
    rot (-(t*v)) * (∏ i, baseFactor (t*a i) (a i*v)) =
      rot (-(drift a t * v / t)) * ↑(bell v) := by
  unfold baseFactor
  rw [prod_mul_distrib,rot_sum (fun i => tanh (t*a i) * (a i*v)),← Complex.ofReal_prod,
    bell_prod ha,← mul_assoc,← rot_add]
  congr 2
  rw [← neg_div,eq_div_iff ht.ne']
  have h : t^2*v = ∑ i, t^2*v*a i^2 := by rw [← mul_sum,← normSq,ha,mul_one]
  have e : t * (∑ i, tanh (t*a i) * (a i*v)) + drift a t*v = t^2*v := by
    unfold drift
    rw [h,mul_sum,sum_mul,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    ring
  linarith only [e]


theorem central_product (ha : normSq a = 1) (ht : 10 ≤ t)
    (hr : lost a t ≤ 1/3) (hv : lost a t*v^2 ≤ t^2/6) :
    ‖psi a t v - rot (-(drift a t * v / t)) * ↑(bell v)‖ ≤
      (3/4*lost a t*v^2+3/8*fourth a*v^4)*exp (-(3/10)*v^2) := by
  rw [← shifted_base ha (by linarith only [ht] : 0 < t),psi,← mul_sub,norm_mul,
    rot_norm,one_mul]
  have h := prod_diff (f := fun i => factor (t*a i) (a i*v))
    (g := fun i => baseFactor (t*a i) (a i*v))
    (p := fun i => price (t*a i) (a i*v)) (fun _ => factor_bound _ _)
    (fun _ => baseFactor_bound _ _) (fun _ => factor_diff _ _) (damping_min a ht v) univ
  rw [price_sum] at h
  exact h.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (decay_central ha ht hr hv))
    (by rw [← price_sum]; exact sum_nonneg (fun _ _ => price_nonneg _ _)))

end SmallCaps.Tilt


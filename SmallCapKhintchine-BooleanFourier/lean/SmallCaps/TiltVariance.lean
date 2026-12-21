import SmallCaps.TiltScalar

noncomputable section
namespace SmallCaps.Tilt
open Real Finset MeasureTheory
variable {n : ℕ} {a : Vec n} {t v x : ℝ}

/-! Variance, drift and logarithmic deficit of the product tilt. -/

def lost (a : Vec n) (t : ℝ) := ∑ i, a i^2 * tanh (t*a i)^2
def power (a : Vec n) (t : ℝ) (i : Fin n) := a i^2 * variance (t*a i)
def retained (a : Vec n) (t : ℝ) := ∑ i, power a t i
def weightedFourth (a : Vec n) (t : ℝ) := ∑ i, a i^2 * power a t i
def deficit (a : Vec n) (t : ℝ) := ∑ i, loss (t*a i)
def drift (a : Vec n) (t : ℝ) := ∑ i, (t*a i)*(t*a i-tanh (t*a i))

theorem lost_pos (ha : normSq a = 1) (ht : 0 < t) : 0 < lost a t := by
  have hn : normSq a ≠ 0 := by rw [ha]; norm_num
  obtain ⟨i,hi,he⟩ := exists_ne_zero_of_sum_ne_zero hn
  have hi' : a i ≠ 0 := fun h => he (by simp [h])
  have hx : sinh (t*a i) ≠ 0 := by
    rw [← sinh_zero]
    exact sinh_injective.ne (mul_ne_zero ht.ne' hi')
  have ht' : tanh (t*a i) ≠ 0 := by
    rw [tanh_eq_sinh_div_cosh]
    exact div_ne_zero hx (cosh_pos _).ne'
  exact sum_pos' (fun _ _ => by positivity) ⟨i,hi,by positivity⟩

theorem lost_nonneg (a : Vec n) (t : ℝ) : 0 ≤ lost a t := by unfold lost; positivity

theorem power_nonneg (a : Vec n) (t : ℝ) (i : Fin n) : 0 ≤ power a t i :=
  mul_nonneg (sq_nonneg _) (variance_pos _).le

theorem retained_eq (ha : normSq a = 1) (t : ℝ) : retained a t = 1 - lost a t := by
  unfold normSq at ha
  simp only [retained,power,variance,mul_sub,mul_one,sum_sub_distrib,ha,lost]

theorem drift_lower (a : Vec n) (t : ℝ) : t^2 * lost a t ≤ 3*drift a t := by
  rw [lost,drift,mul_sum,mul_sum]
  apply sum_le_sum
  intro i _
  rw [← mul_assoc,← mul_pow]
  exact (scalar_bounds _).1

theorem drift_upper (a : Vec n) (t : ℝ) : drift a t ≤ 4*deficit a t := by
  rw [drift,deficit,mul_sum]
  exact sum_le_sum fun i _ => (scalar_bounds _).2

theorem drift_nonneg (a : Vec n) (t : ℝ) : 0 ≤ drift a t := by
  linarith only [drift_lower a t,mul_nonneg (sq_nonneg t) (lost_nonneg a t)]

theorem deficit_bound (a : Vec n) (t : ℝ) : t^2 * lost a t ≤ 12*deficit a t := by
  linarith only [drift_lower a t,drift_upper a t]

theorem deficit_pos (ha : normSq a = 1) (ht : 0 < t) : 0 < deficit a t := by
  linarith only [deficit_bound a t,mul_pos (sq_pos_of_pos ht) (lost_pos ha ht)]

theorem power_bound (a : Vec n) (t : ℝ) (i : Fin n) :
    t^2 * power a t i ≤ tanh (t*a i)^2 := by
  rw [power,← mul_assoc,← mul_pow]
  exact variance_bound _

theorem power_le (a : Vec n) (ht : 10 ≤ t) (i : Fin n) : power a t i ≤ 1/100 := by
  have h₁ : 100 ≤ t^2 := by nlinarith only [ht]
  linarith only [mul_le_mul_of_nonneg_right h₁ (power_nonneg a t i),power_bound a t i,
    tanh_sq_lt_one (t*a i)]

theorem weightedFourth_le (a : Vec n) (t : ℝ) : t^2 * weightedFourth a t ≤ lost a t := by
  rw [weightedFourth,lost,mul_sum]
  apply sum_le_sum
  intro i _
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (power_bound a t i) (sq_nonneg _)

theorem tilt_sq_bound (a : Vec n) (ht : 10 ≤ t) (i : Fin n) :
    a i^2 ≤ lost a t + 1/100 := by
  have h : a i^2 * tanh (t*a i)^2 ≤ lost a t :=
    single_le_sum (f := fun j => a j^2 * tanh (t*a j)^2) (fun _ _ => by positivity) (mem_univ i)
  have h' := power_le a ht i
  unfold power variance at h'
  linarith only [h,h']

theorem fourth_bound (ht : 10 ≤ t) (hr : lost a t ≤ 1/3) :
    fourth a ≤ (9/25) * lost a t := by
  have hq : weightedFourth a t ≤ lost a t / 100 := by
    have h : 0 ≤ weightedFourth a t := sum_nonneg fun i _ =>
      mul_nonneg (sq_nonneg _) (power_nonneg _ _ i)
    linarith only [weightedFourth_le a t,
      mul_le_mul_of_nonneg_right (show 100 ≤ t^2 by nlinarith only [ht]) h]
  have h : fourth a ≤ (7/20)*lost a t + weightedFourth a t := by
    rw [fourth,lost,weightedFourth,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro i _
    have hi : a i^2 ≤ 7/20 := by linarith only [hr,tilt_sq_bound a ht i]
    unfold power variance
    linarith only [mul_le_mul_of_nonneg_right hi
      (show 0 ≤ a i^2*tanh (t*a i)^2 by positivity)]
  linarith only [h,hq]

end SmallCaps.Tilt


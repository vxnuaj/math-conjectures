import SmallCaps.TiltWeight

noncomputable section
namespace SmallCaps.Tilt
open Real Finset MeasureTheory
variable {n : ℕ} {a : Vec n} {t v x : ℝ}

open Complex (I)

/-! A global continuous upper bound, using Jensen only for the tails. -/

def prob (a : Vec n) (t : ℝ) (i : Fin n) := power a t i / retained a t

theorem prob_nonneg (a : Vec n) (t : ℝ) (i : Fin n) : 0 ≤ prob a t i :=
  div_nonneg (power_nonneg _ _ _) (sum_nonneg fun _ _ => power_nonneg _ _ _)

theorem retained_lower (ha : normSq a = 1) (hr : lost a t ≤ 1/3) :
    2/3 ≤ retained a t := by rw [retained_eq ha]; linarith only [hr]

theorem prob_sum (ha : normSq a = 1) (hr : lost a t ≤ 1/3) :
    (∑ i, prob a t i) = 1 := by
  unfold prob
  rw [← Finset.sum_div,← retained,div_self]
  linarith only [retained_lower ha hr]

theorem prob_moment (ha : normSq a = 1) (hr : lost a t ≤ 1/3) :
    t^2 * (∑ i, prob a t i * a i^2) ≤ 3/2*lost a t := by
  have h := retained_lower ha hr
  unfold prob
  simp only [div_mul_eq_mul_div,← Finset.sum_div]
  simp_rw [mul_comm (power a t _) _]
  rw [← weightedFourth,← mul_div_assoc,div_le_iff₀ (by linarith only [h] : 0 < retained a t)]
  linarith only [weightedFourth_le a t,mul_le_mul_of_nonneg_left h (lost_nonneg a t)]

theorem jensen_exp (p f : Vec n) (hp : ∀ i, 0 ≤ p i) (h₁ : (∑ i, p i) = 1) :
    exp (∑ i, p i*f i) ≤ ∑ i, p i * exp (f i) := by
  let y := ∑ i, p i*f i
  have hi (i : Fin n) : p i*((f i-y)+1)*exp y ≤ p i*exp (f i) := by
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (hp _)
    rw [← sub_add_cancel (f i) y] -- use the supporting line at y
    simp only [add_sub_cancel_right,exp_add]
    exact mul_le_mul_of_nonneg_right (add_one_le_exp _) (exp_pos y).le
  have h := sum_le_sum (s := univ) (fun i _ => hi i)
  simp only [← sum_mul,mul_add,mul_sub,mul_one,sum_add_distrib,sum_sub_distrib,h₁] at h
  change exp y ≤ _
  unfold y at *
  simpa using h

def periodicLog (b v : ℝ) := -(sin (b*v)^2 / (3*b^2))

theorem psi_jensen (ha : normSq a = 1) (hr : lost a t ≤ 1/3) (v : ℝ) :
    ‖psi a t v‖ ≤ ∑ i, prob a t i * exp (periodicLog (a i) v) := by
  apply (psi_bound _ _ _).trans
  apply le_trans _ (jensen_exp (prob a t) (fun i => periodicLog (a i) v)
    (prob_nonneg _ _) (prob_sum ha hr))
  apply exp_le_exp.mpr
  apply sum_le_sum
  intro i _
  by_cases hi : a i = 0
  · simp [prob,power,damping,hi]
  have h := retained_lower ha hr
  have hL : 0 < retained a t := by linarith only [h]
  unfold prob power periodicLog damping
  field_simp
  linarith only [mul_le_mul_of_nonneg_left h
    (mul_nonneg (variance_pos (t*a i)).le (sq_nonneg (sin (a i*v))))]

def tailWeight (t r v : ℝ) : ℝ := min ‖weight t v‖ (6*r*v^2/t^2)
def tailTerm (t r b v : ℝ) := tailWeight t r v * exp (periodicLog b v)
def tailCost (a : Vec n) (t v : ℝ) :=
  6*lost a t/t^2 * (v^2 * bell v) +
    ∑ i, prob a t i * tailTerm t (lost a t) (a i) v

theorem tailTerm_nonneg {r : ℝ} (hr : 0 ≤ r) (t b v : ℝ) : 0 ≤ tailTerm t r b v := by
  unfold tailTerm tailWeight
  positivity

theorem centralCost_nonneg (ha : normSq a = 1) (ht : 0 < t) (v : ℝ) :
    0 ≤ centralCost a t v := by
  have h₁ := deficit_pos ha ht
  have h₂ := lost_nonneg a t
  have h₃ := bell_pos v
  unfold centralCost fourth
  positivity

theorem tailCost_nonneg (a : Vec n) (t v : ℝ) : 0 ≤ tailCost a t v := by
  have h₁ := lost_nonneg a t
  have h₂ := bell_pos v
  exact add_nonneg (by positivity) (sum_nonneg fun _ _ =>
    mul_nonneg (prob_nonneg _ _ _) (tailTerm_nonneg h₁ _ _ _))

theorem contrast_tail (ha : normSq a = 1) (ht : 0 < t) (hr : lost a t ≤ 1/3)
    (hv : t^2/6 ≤ lost a t*v^2) : contrast a t v ≤ tailCost a t v := by
  have h₁ : 1 ≤ 6*lost a t*v^2/t^2 := by rw [one_le_div (by positivity)]; linarith only [hv]
  have h₂ : tailWeight t (lost a t) v = ‖weight t v‖ := min_eq_left ((weight_le ht v).trans h₁)
  have h₃ : (weight t v * psi a t v).re ≤
      ∑ i, prob a t i * tailTerm t (lost a t) (a i) v := by
    apply (Complex.re_le_norm _).trans
    rw [norm_mul]
    apply le_trans (mul_le_mul_of_nonneg_left (psi_jensen ha hr v) (norm_nonneg _))
    rw [mul_sum]
    exact le_of_eq (sum_congr rfl (fun i _ => by rw [tailTerm,h₂,mul_left_comm]))
  have h₄ : -(weight t v).re ≤ 6*lost a t*v^2/t^2 :=
    (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans ((weight_le ht v).trans h₁))
  rw [← div_mul_eq_mul_div] at h₄
  unfold contrast tailCost
  linarith only [h₃,mul_le_mul_of_nonneg_right h₄ (bell_pos v).le]

theorem contrast_le (ha : normSq a = 1) (ht : 10 ≤ t) (hr : lost a t ≤ 1/3) (v : ℝ) :
    contrast a t v ≤ centralCost a t v + tailCost a t v := by
  have ht' : 0 < t := by linarith only [ht]
  rcases le_total (lost a t*v^2) (t^2/6) with h|h
  · exact (contrast_central ha ht hr h).trans (le_add_of_nonneg_right (tailCost_nonneg _ _ _))
  exact (contrast_tail ha ht' hr h).trans (le_add_of_nonneg_left (centralCost_nonneg ha ht' v))

end SmallCaps.Tilt


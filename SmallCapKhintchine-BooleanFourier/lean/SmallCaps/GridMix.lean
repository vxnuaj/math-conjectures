import SmallCaps.GridCross
import SmallCaps.TailTaylor

noncomputable section
namespace SmallCaps.Grid
open Real Finset Filter Topology MeasureTheory
variable {n k j m l : ℕ} {x y z t a b r h s u v B c : ℝ} {o : Bool} {f g : ℝ → ℝ} {A d e w : Vec n} {i : Fin n} {p : Fin n → ℤ}
variable {β : Fin n → ℕ} {S T : Finset (Fin n)}

/-! Decoupling at bounded frequencies, without dividing by a cosine. -/

theorem tan_error (x : ℝ) : |sin x - cos x*x| ≤ |x| *x^2 := by
  apply (abs_sub_le _ x _).trans
  rw [← one_sub_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr (cos_le_one _))]
  have h := GV.sin_err x
  rw [pow_succ,sq_abs] at h
  linarith only [h,mul_le_mul_of_nonneg_right (one_sub_sq_div_two_le_cos (x := x))
    (abs_nonneg x),mul_nonneg (abs_nonneg x) (sq_nonneg x)]

def weight (x y : ℝ) := x^2+y^2
def model (x y : ℝ) := cos x*cos y*exp (-(x*y))
theorem mixed_small (x y : ℝ) :
    |sin x*sin y-cos x*cos y*(x*y)| ≤ |x| *|y| *weight x y := by
  apply (abs_sub_le _ (cos x*x*sin y) _).trans
  rw [← sub_mul,show cos x*x*sin y-cos x*cos y*(x*y) = cos x*x*(sin y-cos y*y) by ring,
    abs_mul,abs_mul,abs_mul]
  have h := mul_le_mul (tan_error x) (abs_sin_le_abs (x := y)) (abs_nonneg _) (by positivity)
  have he := mul_le_mul (mul_le_of_le_one_left (abs_nonneg x) (abs_cos_le_one x))
    (tan_error y) (abs_nonneg _) (abs_nonneg _)
  unfold weight
  linarith only [h,he]

theorem weight_nn (x y : ℝ) : 0 ≤ weight x y := by unfold weight; positivity
theorem weight_bound (x y : ℝ) : |x| *|y| ≤ weight x y := by
  unfold weight
  linarith only [sq_nonneg (|x|-|y|),sq_abs x,sq_abs y,sq_nonneg x,sq_nonneg y]

theorem weight_exp (x y : ℝ) : exp (max 0 (-(x*y))) ≤ exp (weight x y) := by
  apply exp_le_exp.mpr
  exact max_le (weight_nn _ _) ((neg_le_abs _).trans (by rw [abs_mul]; exact weight_bound x y))

theorem trig_bound (x y : ℝ) : |cos x*cos y| ≤ 1 := by
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one y)).trans (abs_cos_le_one x)

theorem model_bound (x y : ℝ) : |model x y| ≤ exp (weight x y) := by
  rw [model,abs_mul,abs_of_pos (exp_pos _)]
  exact (mul_le_of_le_one_left (exp_pos _).le (trig_bound x y)).trans
    ((exp_le_exp.mpr (le_max_right _ _)).trans (weight_exp _ _))

theorem mixed_error (x y : ℝ) :
    |cos (x+y)-model x y| ≤ 2*|x| *|y| *weight x y*exp (weight x y) := by
  have h1 := exp_le_exp.mpr (weight_nn x y)
  rw [exp_zero] at h1
  have h2 : |exp (-(x*y))-1-(-(x*y))| ≤ |x| *|y| *weight x y*exp (weight x y) := by
    apply le_trans (GV.exp_error _)
    rw [neg_sq,← sq_abs (x*y),abs_mul,sq]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (weight_bound x y) (by positivity))
      (weight_exp x y) (exp_pos _).le (mul_nonneg (by positivity) (weight_nn x y))
  rw [cos_add,model,show cos x*cos y-sin x*sin y-cos x*cos y*exp (-(x*y)) =
    -(sin x*sin y-cos x*cos y*(x*y))-cos x*cos y*(exp (-(x*y))-1-(-(x*y))) by ring]
  apply (abs_sub _ _).trans
  rw [abs_neg,abs_mul]
  linarith only [mul_le_of_le_one_left (abs_nonneg (exp (-(x*y))-1-(-(x*y))))
    (trig_bound x y),h2,mixed_small x y,mul_le_mul_of_nonneg_left h1
    (mul_nonneg (by positivity : 0 ≤ |x| *|y|) (weight_nn x y))]


theorem weight_sum (d w : Vec n) :
    ∑ i, weight (d i) (w i) = normSq d+normSq w := sum_add_distrib

theorem model_prod (he : QI.orth d w) :
    ∏ i, model (d i) (w i) = (∏ i, cos (d i))*(∏ i, cos (w i)) := by
  simp only [model,prod_mul_distrib,← exp_sum,sum_neg_distrib,
    show ∑ i, d i*w i=0 from he,neg_zero,exp_zero,mul_one]

theorem mixed_prod (he : QI.orth d w) (ht : normSq d+normSq w ≤ B)
    (hr : 0 ≤ r) (hm : ∀ i, |d i| * |w i| ≤ r) :
    |(∏ i, cos (d i+w i))-(∏ i, cos (d i))*(∏ i, cos (w i))| ≤
    2*r*B*exp B*exp (B+1) := by
  rw [← model_prod he]
  have h0 (i) := weight_nn (d i) (w i)
  have ht' : ∑ i, weight (d i) (w i) ≤ B := by rwa [weight_sum]
  have hb := (add_nonneg (QI.nn d) (QI.nn w)).trans ht
  have hu (i) := (single_le_sum (f := fun j => weight (d j) (w j)) (fun j _ =>
      h0 j) (mem_univ i)).trans ht'
  have hh := QI.difference (f := fun i => cos (d i+w i)) (g := fun i => model (d i) (w i))
    (v := fun i => weight (d i) (w i))
    (p := fun i => 2*r*weight (d i) (w i)*exp B)
    (fun i => (abs_cos_le_one _).trans (one_le_exp_iff.mpr (h0 i))) (fun i => model_bound _ _)
    (fun i => by
      apply le_trans (mixed_error _ _)
      rw [mul_assoc 2]
      exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hm i)
        (by norm_num)) (h0 i)) (exp_le_exp.mpr (hu i)) (exp_pos _).le (mul_nonneg
          (by positivity) (h0 i))) (fun i => by linarith only [h0 i])
  rw [← sum_mul,← mul_sum] at hh
  exact hh.trans (mul_le_mul (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ht' (by positivity)) (exp_pos _).le)
    (exp_le_exp.mpr (by linarith only [ht'])) (exp_pos _).le (by positivity))

theorem bell_prod (d : Vec n) :
    |(∏ i, cos (d i))-exp (-(normSq d/2))| ≤ fourth d/8*exp 1 := by
  have hh := QI.difference (f := fun i => cos (d i)) (g := fun i => Tilt.bell (d i))
    (v := fun _ => 0) (p := fun i => d i^4/8)
    (fun i => by rw [exp_zero]; exact abs_cos_le_one _)
    (fun i => by rw [exp_zero,abs_of_pos (Tilt.bell_pos _)]; exact Tilt.bell_le _)
    (fun _ => Tilt.cos_bell _) (fun _ => by norm_num)
  simpa only [Tilt.bell,← exp_sum,← sum_div,sum_neg_distrib,sum_const_zero,zero_add,
    normSq,fourth] using hh

end SmallCaps.Grid


import SmallCaps.TiltGaussian

noncomputable section
namespace SmallCaps.Tilt
open Real Finset MeasureTheory
variable {n : ℕ} {a : Vec n} {t v x : ℝ}

open Complex (I)

open Filter Topology

open ProbabilityTheory

/-! Laplace transform over any finite sign cube, allowing zero weights. -/

theorem cube_cosh (a : Vec n) (s : Finset (Fin n)) (z : ℂ) :
    (∑ x : Cube n, Complex.exp (z * ↑(∑ i ∈ s, a i*X x i))) =
      2^n * ∏ i ∈ s, Complex.cosh (z*a i) := by
  induction s using Finset.induction_on with
  | empty => simp [Cube]
  | @insert i s hi ih =>
    let P := fun x : Cube n => Complex.exp (z * ↑(∑ j ∈ insert i s, a j*X x j))
    have h (x : Cube n) : P x + P (flip i x) =
        (2 * Complex.cosh (z*a i)) * Complex.exp (z*↑(∑ j ∈ s, a j*X x j)) := by
      have e : (∑ j ∈ s, a j * X (flip i x) j) = ∑ j ∈ s, a j * X x j := by
        apply sum_congr rfl
        intro j hj
        have hn : j ≠ i := by rintro rfl; contradiction
        simp [X,flip,hn]
      unfold P
      rw [sum_insert hi,sum_insert hi,e,X_flip,Complex.ofReal_add,Complex.ofReal_add,
        mul_add,mul_add,Complex.exp_add,Complex.exp_add,Complex.cosh]
      cases hx : x i <;> simp [X,hx] <;> ring
    have hf := sum_congr (s₁ := univ) rfl (fun j _ => h j)
    rw [sum_add_distrib,Equiv.sum_comp,← mul_sum,ih] at hf
    rw [prod_insert hi]
    change (∑ x, P x) = _
    linear_combination (norm := ring) hf / 2

theorem cosh_prod (a : Vec n) (t v : ℝ) :
    (∑ x, Complex.exp (ray t v * ↑(lin a x))) =
      2^n * ↑(∏ i, cosh (t*a i)) * ∏ i, factor (t*a i) (a i*v) := by
  have he (i : Fin n) :
      Complex.cosh (ray t v * ↑(a i)) = ↑(cosh (t*a i)) * factor (t*a i) (a i*v) := by
    rw [← factor_cosh]
    congr 1
    unfold ray
    push_cast
    ring
  unfold lin
  rw [cube_cosh]
  simp_rw [he]
  rw [prod_mul_distrib,← Complex.ofReal_prod,mul_assoc]

theorem deficit_prod (ha : normSq a = 1) (t : ℝ) :
    exp (-deficit a t) = exp (-(t^2/2)) * ∏ i, cosh (t*a i) := by
  unfold deficit loss
  unfold normSq at ha
  simp only [sum_sub_distrib,mul_pow,← sum_div,← mul_sum,ha,mul_one]
  rw [neg_sub,sub_eq_neg_add,exp_add,exp_sum]
  simp only [exp_log (cosh_pos _)]

def sample (t y v : ℝ) :=
  (↑(exp (t*y-t^2/2)) : ℂ) * (weight t v * rot (v*(y-t)))

theorem sample_eq (t y v : ℝ) :
    sample t y v = (↑(exp (-(t^2/2))) * weight t v * rot (-(t*v))) *
      Complex.exp (ray t v * y) := by
  unfold sample rot ray
  rw [Complex.ofReal_exp,Complex.ofReal_exp]
  have e : (↑(t*y-t^2/2 : ℝ) : ℂ) + ↑(v*(y-t))*I =
      (↑(-(t^2/2) : ℝ) : ℂ) + ↑(-(t*v))*I + ((t:ℂ)+v*I)*y := by push_cast; ring
  calc
    _ = weight t v * Complex.exp (↑(t*y-t^2/2 : ℝ) + ↑(v*(y-t))*I) := by rw [Complex.exp_add]; ring
    _ = _ := by rw [e,Complex.exp_add,Complex.exp_add]; ring

theorem sample_sum (ha : normSq a = 1) (t v : ℝ) :
    (∑ x, sample t (lin a x) v) = (2:ℂ)^n * ↑(exp (-deficit a t)) * (weight t v * psi a t v) := by
  simp_rw [sample_eq]
  rw [← mul_sum,cosh_prod,deficit_prod ha,Complex.ofReal_mul,psi]
  ring

theorem sample_int (ht : 0 < t) (y : ℝ) : Integrable (sample t y) :=
  (weight_rot_int ht (y-t)).const_mul _

theorem sample_integral (ht : 0 < t) (y : ℝ) :
    (∫ v, sample t y v) = ↑(scale t * max (y-t) 0) := by
  unfold sample
  rw [integral_const_mul,ramp_inverse ht,ramp_real,← Complex.ofReal_mul,← Complex.ofReal_mul]
  congr 1
  have he : exp (t*y-t^2/2) * exp (-(t*(y-t))) = exp (t^2/2) := by
    rw [← exp_add]
    congr 1
    ring
  unfold scale
  rw [← he]
  ring


theorem cube_integral (ha : normSq a = 1) (ht : 0 < t) :
    exp (-deficit a t) * walkIntegral a t =
      scale t * E (fun x => max (lin a x-t) 0) := by
  have hi := integral_finsetSum (μ := volume) (s := univ) (fun x _ =>
    sample_int ht (lin a x))
  simp_rw [sample_sum ha,integral_const_mul,sample_integral ht] at hi
  rw [← Complex.ofReal_sum,← mul_sum] at hi
  have h := congrArg Complex.re hi
  rw [← Complex.ofReal_ofNat (n := 2),← Complex.ofReal_pow,← Complex.ofReal_mul,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.ofReal_re] at h
  have h₁ : walkIntegral a t = (∫ v, weight t v * psi a t v).re :=
    integral_re (tilted_integrable ht a)
  rw [h₁,E,← mul_div_assoc,eq_div_iff (by positivity)]
  linarith only [h]

theorem strict (ha : normSq a = 1) (ht : 10 ≤ t) :
    E (fun x => max (lin a x - t) 0) < gaussian (fun z => max (z-t) 0) := by
  have ht' : 0 < t := by linarith only [ht]
  have h := spectral_strict ha ht
  rw [cube_integral ha ht',normal_identity ht'] at h
  exact lt_of_mul_lt_mul_left h (scale_pos ht').le

end SmallCaps.Tilt

namespace SmallCaps

theorem yuComparison : YuComparison :=
  ⟨10,fun {_} _ ha _ ht => Tilt.strict ha ht⟩

theorem stop10 : Stop 10 :=
  scaled_stop_at (by norm_num) (fun {_} _ ha _ ht => Tilt.strict ha ht)

theorem stop24 : Stop 24 :=
  scaled_stop_at (by norm_num) (fun {_} _ ha _ ht => Tilt.strict ha (by linarith only [ht]))

theorem mainResults : Envelopes ∧ WidthExclusion ∧ ExactWidth :=
  envelopes_and_widths yuComparison (by norm_num) capPeak

theorem envelopes : Envelopes := mainResults.1
theorem widths : WidthExclusion := mainResults.2.1
theorem exactWidth : ExactWidth := mainResults.2.2

end SmallCaps


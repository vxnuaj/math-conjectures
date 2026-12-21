import EvenKhintchine.Exclude
import EvenKhintchine.Power
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Complex.ExponentialBounds

noncomputable section
namespace EK
open Real
variable {p q s : ℝ}

private theorem log_bound : 313/250 ≤ log (7/2) := by
  rw [le_log_iff_exp_le (by norm_num),show (313:ℝ)/250 = 313/500+313/500 by norm_num,exp_add]
  have hh := exp_bound' (show (0:ℝ) ≤ 313/500 by norm_num) (by norm_num)
    (show (0:ℕ) < 7 by decide)
  norm_num [Finset.sum_range_succ,Nat.factorial] at hh
  nlinarith [exp_pos (313/500)]

private theorem line_endpoint (hq : 0 < q) (ht : q < 1) :
    1 + coeff q*(7/4-1) + q/1000 ≤ (7/2:ℝ)^(q/2) := by
  rw [Real.rpow_def_of_pos (by norm_num)]
  have h := mul_le_mul_of_nonneg_right log_bound (show 0 ≤ q/2 by positivity)
  apply le_trans _ (Real.exp_le_exp.mpr h)
  rw [show (313:ℝ)/250*(q/2) = (↑(4:ℕ):ℝ) * (313*q/2000) by push_cast;ring,Real.exp_nat_mul]
  apply le_trans _ (pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp (313*q/2000)) 4)
  unfold coeff
  linarith only [show 0 ≤ q^4 by positivity,show 0 ≤ q^3 by positivity,
    mul_le_mul_of_nonneg_left ht.le (sq_nonneg q),sq_nonneg q]

theorem line_bound (hq : 0 < q) (ht : q < 1) (hs : 1 ≤ s) (hs' : s ≤ 7/4) :
    1 + coeff q*(s-1) + q/1000 ≤ (2*s)^(q/2) := by
  have h2 : 1 + q/1000 ≤ (2:ℝ)^(q/2) := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    linarith [Real.add_one_le_exp (log 2*(q/2)),mul_lt_mul_of_pos_right log_two_gt_d9 hq]
  let a := (7-4*s)/3
  let b := (4*s-4)/3
  have ha : 0 ≤ a := by unfold a; linarith
  have hb : 0 ≤ b := by unfold b; linarith
  have hh := (Real.concaveOn_rpow (show 0 ≤ q/2 by positivity) (by linarith)).2
    (show (2:ℝ) ∈ Set.Ici 0 by norm_num) (show (7/2:ℝ) ∈ Set.Ici 0 by norm_num)
    ha hb (by unfold a b; ring)
  simp only [smul_eq_mul,show a*2+b*(7/2)=2*s by unfold a b; ring] at hh
  apply le_trans _ hh
  apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_left h2 ha)
    (mul_le_mul_of_nonneg_left (line_endpoint hq ht) hb))
  unfold a b
  exact le_of_eq (by ring)

private lemma deriv_pos (hp : 2 < p) {u : ℝ} (hu : 0 ≤ u) :
    derivPower p u = u^((p-2)+1) := by
  unfold derivPower
  rw [← Real.rpow_natCast_mul hu,Real.rpow_add_one' hu (by linarith : p-2+1 ≠ 0)]
  push_cast
  rw [show 2*(p/2-1) = p-2 by ring,mul_comm]

private lemma deriv_neg (p x : ℝ) : derivPower p (-x) = -derivPower p x := by
  simp [derivPower]

private lemma sym_pos (hp : 2 < p) (ht : p < 3) {u : ℝ} (hu : 0 ≤ u) :
    (derivPower p (u+1)-derivPower p (u-1))/2 ≤ 1 + coeff (p-2)*u^2 := by
  rcases le_total u 1 with h|h
  · rw [show u-1 = -(1-u) by ring,deriv_neg,sub_neg_eq_add,deriv_pos hp (by linarith),
      deriv_pos hp (by linarith),add_comm u]
    exact inner (by linarith) (by linarith) hu h
  · rw [deriv_pos hp (by linarith),deriv_pos hp (by linarith)]
    exact outer (by linarith) (by linarith) h

private lemma sym (hp : 2 < p) (ht : p < 3) (u : ℝ) :
    (derivPower p (u+1)-derivPower p (u-1))/2 ≤ 1 + coeff (p-2)*u^2 := by
  rcases le_total 0 u with h|h
  · exact sym_pos hp ht h
  have hh := sym_pos hp ht (neg_nonneg.mpr h)
  rw [show -u+1 = -(u-1) by ring,show -u-1 = -(u+1) by ring,
    deriv_neg,deriv_neg,neg_sq] at hh
  linarith

private lemma deriv_scale (p b u : ℝ) :
    derivPower p (b*u) = b*(b^2)^((p-2)/2)*derivPower p u := by
  unfold derivPower
  rw [mul_pow,Real.mul_rpow (sq_nonneg _) (sq_nonneg _),show (p-2)/2=p/2-1 by ring]
  ring

theorem envelope (hp : 2 < p) (ht : p < 3) : Envelope p := by
  intro b hb h1 hs
  have hb2 := sq_pos_of_ne_zero hb
  let q := p-2
  have hq : 0 < q := by unfold q;linarith
  have hq' : q < 1 := by unfold q;linarith
  let s := (b^2)⁻¹
  let r := (b^2)^(q/2)
  have hr : 0 < r := Real.rpow_pos_of_pos hb2 _
  have hr' : 1/2 ≤ r := by
    have hh := Real.rpow_le_rpow_of_exponent_ge hb2 h1 (show q/2 ≤ 1 by linarith)
    rw [Real.rpow_one] at hh
    apply le_trans _ hh
    rw [inv_lt_iff_one_lt_mul₀ hb2] at hs
    linarith
  have hh := line_bound hq hq' (one_le_inv₀ hb2 |>.mpr h1) hs.le
  rw [Real.mul_rpow (by norm_num) (by positivity),Real.inv_rpow hb2.le] at hh
  have hh' : r*(1+coeff q*(s-1)) ≤ bench p - 3*eta p := by
    have hmul := mul_le_mul_of_nonneg_left hh hr.le
    change _ ≤ r*((2:ℝ)^(q/2)*r⁻¹) at hmul
    rw [mul_comm _ r⁻¹,← mul_assoc,mul_inv_cancel₀ hr.ne',one_mul] at hmul
    unfold eta bench
    rw [show p/2-1=q/2 by unfold q;ring]
    change _ ≤ (2:ℝ)^(q/2) - 3*(q/10000)
    unfold s
    linarith only [hmul,mul_le_mul_of_nonneg_right hr' hq.le,hq]
  refine ⟨r * coeff q,fun y => ?_⟩
  rw [show y+b = b*(y/b+1) by field_simp, show y-b = b*(y/b-1) by field_simp,
    deriv_scale,deriv_scale]
  calc
    _ = b^2*r*((derivPower p (y/b+1)-derivPower p (y/b-1))/2) := by unfold r q;ring
    _ ≤ b^2*r*(1+coeff q*(y/b)^2) :=
      mul_le_mul_of_nonneg_left (sym hp ht _) (by positivity)
    _ = b^2*(r*(1+coeff q*(s-1))) + r*coeff q*(y^2-(1-b^2)) := by
      unfold s
      field_simp
      ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hh' hb2.le) le_rfl
end EK

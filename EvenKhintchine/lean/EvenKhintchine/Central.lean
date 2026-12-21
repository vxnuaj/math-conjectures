import EvenKhintchine.Mellin

noncomputable section
namespace EK.Transition.Pattern
open Real MeasureTheory Set
variable {m : ℕ} (a : Pattern m) {p q R x : ℝ}

def core (x : ℝ) :=
  let u := x / √m
  if u ≤ π/2 then (cos u^m - a.P u)/u^4 else 0

def H := front a.core

theorem core_meas : Measurable a.core := by
  have h := a.P_cont.measurable
  unfold core;dsimp
  exact Measurable.ite (measurableSet_le (by fun_prop) measurable_const) (by fun_prop) (by fun_prop)

theorem core_error (hR : 1 ≤ R) (hw : a.w ≤ (R-1)^2)
    (hm : 4 + 16*a.w ≤ (m:ℝ)) (hx : 0 < x) :
    |a.core x - a.C * A0 x| ≤ (12*R^4*a.w/m) * body x := by
  have hw' := a.w_nn
  have hm' : 0 < (m:ℝ) := by linarith
  let u := x / √m
  have hu : 0 < u := by unfold u;positivity
  have he : (m:ℝ)*u^2 = x^2 := by
    unfold u; rw [div_pow,sq_sqrt hm'.le];field_simp
  by_cases h : u ≤ π/2
  · have hh := a.central_error hR hw hm (show |u| ≤ π/2 by rwa [abs_of_pos hu])
    rw [he] at hh
    change |(if u ≤ π/2 then _ else _) - _| ≤ _
    rw [if_pos h,A0,div_sub' (by positivity : u^4 ≠ 0),abs_div,abs_of_pos (pow_pos hu 4),
      div_le_iff₀ (pow_pos hu 4)]
    convert! hh.trans _ using 1
    · congr 1;ring
    · rw [body,show x^4=(x^2)^2 by ring,← he]
      field_simp
      ring_nf
      linarith only [hw']
  · have h1 : 1 < u := by linarith [pi_gt_three]
    have h2 : (m:ℝ) ≤ x^2 := by
      rw [← he];exact le_mul_of_one_le_right hm'.le (one_le_pow₀ h1.le)
    change |(if u ≤ π/2 then _ else _) - _| ≤ _
    rw [if_neg h,zero_sub,abs_neg,abs_mul,A0,abs_of_pos (by positivity : 0 < exp (-(x^2)/2)/12)]
    have hc : |a.C|/12 ≤ R^2*a.w := by linarith only [a.C_control hR hw]
    rw [← mul_div_assoc,← div_mul_eq_mul_div]
    refine (mul_le_mul hc (exp_le_exp.mpr (show -(x^2)/2 ≤ -(x^2)/32 by nlinarith))
      (exp_pos _).le (by positivity)).trans ?_
    rw [body,← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
    rw [div_mul_eq_mul_div,le_div_iff₀ hm']
    have h3 : (m:ℝ) ≤ 12*R^2*(1+x^2+x^4) := by
      nlinarith [one_le_pow₀ hR (n:=2),mul_le_mul_of_nonneg_right (one_le_pow₀ hR (n:=2))
        (by positivity : 0 ≤ 1+x^2+x^4),sq_nonneg (x^2)]
    linarith only [mul_le_mul_of_nonneg_left h3 (show 0 ≤ R^2*a.w by positivity)]

theorem core_bound (hR : 1 ≤ R) (hw : a.w ≤ (R-1)^2)
    (hm : 4 + 16*a.w ≤ (m:ℝ)) (hx : 0 < x) :
    |a.core x| ≤ (12*R^4*a.w/m + |a.C|) * body x := by
  have h := a.core_error hR hw hm hx
  have ha := abs_sub_abs_le_abs_sub (a.core x) (a.C * A0 x)
  rw [abs_mul] at ha
  linarith only [ha,h,mul_le_mul_of_nonneg_left (A0_le x) (abs_nonneg a.C)]

theorem core_int (hR : 1 ≤ R) (hw : a.w ≤ (R-1)^2)
    (hm : 4 + 16*a.w ≤ (m:ℝ)) (hp : p ∈ Icc (2:ℝ) 3) :
    IntegrableOn (fun x : ℝ => x^(3-p)*a.core x) (Ioi 0) :=
  front_int hp a.core_meas (fun _ hx => a.core_bound hR hw hm hx)

theorem H_error (hR : 1 ≤ R) (hw : a.w ≤ (R-1)^2)
    (hm : 4 + 16*a.w ≤ (m:ℝ)) (hp : p ∈ Icc (2:ℝ) 3) :
    |a.H p - a.C * A p| ≤ 12*R^4*a.w/m * major := by
  have he : a.H p - a.C * A p = front (fun x => a.core x - a.C * A0 x) p := by
    unfold H A front
    rw [← integral_const_mul, ← integral_sub (a.core_int hR hw hm hp)
      ((A0_int hp).integrable.const_mul _)]
    congr 1;ext;ring
  rw [he]
  exact front_bound hp (fun _ hx => a.core_error hR hw hm hx)

theorem H_lip (hR : 1 ≤ R) (hw : a.w ≤ (R-1)^2)
    (hm : 4 + 16*a.w ≤ (m:ℝ)) (hp : p ∈ Icc (2:ℝ) 3) (hq : q ∈ Icc (2:ℝ) 3) :
    |a.H p - a.H q| ≤ (2*(12*R^4*a.w/m + |a.C|)*major) * |p-q| :=
  front_lip hp hq a.core_meas (fun _ hx => a.core_bound hR hw hm hx)
end EK.Transition.Pattern

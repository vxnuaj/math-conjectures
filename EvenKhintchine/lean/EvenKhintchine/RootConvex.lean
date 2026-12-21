import EvenKhintchine.RootKernel

noncomputable section
namespace EK.SqrtChord
open Real Set Minor
variable {x y z d v : ℝ}

theorem strong_kernel (hd : 1/16 ≤ d) (v : ℝ) (hx : 0 < x) (h : x < y) (h' : y < z) :
    0 ≤ chord x y z (K d (x^2) v) (K d (y^2) v) (K d (z^2) v) := by
  let f := fun u : ℝ => K d (u^2) v
  let g := fun u : ℝ => -2*d/u - 2*u*v
  have df (u : ℝ) (hu : 0 < u) : HasDerivAt f (f u * g u) u := by
    have h1 := (hasDerivAt_id' u).fun_pow 2
    have h2 := (h1.rpow_const (p:= -d) (.inl (by positivity))).mul
      ((h1.neg.mul_const v).exp)
    convert! h2 using 1
    unfold f g K
    simp only [Pi.neg_apply]
    rw [rpow_sub_one (by positivity : u^2 ≠ 0)]
    field_simp
    ring
  have dg (u : ℝ) (hu : 0 < u) : HasDerivAt g (2*d/u^2-2*v) u := by
    have h1 := hasDerivAt_id' u
    convert! (((hasDerivAt_const u (-2*d)).div h1 hu.ne').sub ((h1.const_mul 2).mul_const v)) using 1
    ring
  have hf : ConvexOn ℝ (Ioi 0) f := by
    have hm : MonotoneOn (fun u => f u*g u) (Ioi 0) := by
      have dh (u : ℝ) (hu : 0 < u) := (df u hu).mul (dg u hu)
      apply monotoneOn_of_deriv_nonneg (convex_Ioi _)
        (fun u hu => (dh u hu).continuousAt.continuousWithinAt)
        (fun u hu => (dh u (interior_subset hu)).differentiableAt.differentiableWithinAt)
      intro u hu
      have hu' : 0 < u := interior_subset hu
      rw [(dh u hu').deriv,mul_assoc,← mul_add]
      refine mul_nonneg (by unfold f K;positivity) ?_
      apply nonneg_of_mul_nonneg_left _ (sq_pos_of_pos hu')
      rw [show (g u * g u + (2*d/u^2-2*v))*u^2 =
        (2*d+2*u^2*v-1/2)^2+4*d-1/4 by unfold g;field_simp;ring]
      linarith only [hd,sq_nonneg (2*d+2*u^2*v-1/2)]
    apply MonotoneOn.convexOn_of_deriv (convex_Ioi _)
      (fun u hu => (df u hu).continuousAt.continuousWithinAt)
      (fun u hu => (df u (interior_subset hu)).differentiableAt.differentiableWithinAt)
    intro t ht u hu he
    rw [(df t (interior_subset ht)).deriv,(df u (interior_subset hu)).deriv]
    exact hm (interior_subset ht) (interior_subset hu) he
  have hxz : 0 < z-x := by linarith
  have hi := hf.2 (show x ∈ Ioi (0:ℝ) from hx) (show z ∈ Ioi (0:ℝ) from hx.trans (h.trans h'))
    (div_nonneg (sub_nonneg.mpr h'.le) hxz.le) (div_nonneg (sub_nonneg.mpr h.le) hxz.le)
    (by field_simp; ring)
  simp only [smul_eq_mul,show (z-y)/(z-x)*x+(y-x)/(z-x)*z = y by field_simp;ring] at hi
  field_simp at hi
  unfold chord
  change 0 ≤ (z-y)*(f x-f y)+(y-x)*(f z-f y)
  linarith only [hi]

theorem power_kernel (hd : 0 < d) (hx : 0 < x) (h : x < y) (h' : y < z) :
    0 ≤ chord x y z ((x^2)^(-d)) ((y^2)^(-d)) ((z^2)^(-d)) := by
  have hy := hx.trans h
  have hz := hy.trans h'
  have he (u : ℝ) (hu : 0 < u) :
      (y^2)^(-d)*(1-2*d/y*(u-y)) ≤ (u^2)^(-d) := by
    rw [← Real.rpow_natCast_mul hy.le,← Real.rpow_natCast_mul hu.le]
    push_cast
    have hl := log_le_sub_one_of_pos (div_pos hu hy)
    rw [log_div hu.ne' hy.ne'] at hl
    rw [rpow_def_of_pos hu,rpow_def_of_pos hy]
    let t := (log u-log y)*(2 * -d)
    rw [show log u*(2 * -d) = log y*(2 * -d)+t by unfold t;ring,exp_add]
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    apply le_trans _ (add_one_le_exp _)
    unfold t
    simp only [div_eq_mul_inv] at hl ⊢
    linarith only [mul_le_mul_of_nonneg_left hl hd.le,
      congrArg (fun r => d*r) (mul_inv_cancel₀ hy.ne')]
  unfold chord
  linarith only [mul_le_mul_of_nonneg_left (he x hx) (sub_nonneg.mpr h'.le),
    mul_le_mul_of_nonneg_left (he z hz) (sub_nonneg.mpr h.le)]
end EK.SqrtChord

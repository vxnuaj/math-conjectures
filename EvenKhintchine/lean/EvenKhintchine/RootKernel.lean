import EvenKhintchine.Scalar
import Mathlib.Analysis.Convex.Deriv

noncomputable section
namespace EK.SqrtChord
open Real Set Minor
variable {x y z r d v : ℝ}

private lemma left_log (hr : 1 ≤ r) :
    r*log r-r+1 ≤ (r-1)^2/2 := by
  let f := fun u : ℝ => (u-1)^2/2-(u*log u-u+1)
  have hd (u : ℝ) (hu : 1 ≤ u) : HasDerivAt f (u-1-log u) u := by
    have h := hasDerivAt_id' u
    have h0 : 0 < u := by linarith
    convert! ((((h.sub_const 1).pow 2).div_const 2).sub
      (((h.mul (hasDerivAt_log h0.ne')).sub h).add_const 1)) using 1
    field_simp
    ring
  have h : MonotoneOn f (Ici 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
      (fun u hu => (hd u hu).continuousAt.continuousWithinAt)
      (fun u hu => (hd u (interior_subset hu)).differentiableAt.differentiableWithinAt)
    intro u hu
    have hu' : 1 ≤ u := interior_subset hu
    rw [(hd u hu').deriv]
    exact sub_nonneg.mpr (log_le_sub_one_of_pos (by linarith))
  have h1 := h self_mem_Ici hr hr
  simpa [f] using h1

private lemma right_log (hr : 0 < r) (hr' : r ≤ 1) :
    r*log r-r+1 ≤ (r-1)^2/(1+r) := by
  let f := fun u : ℝ => log u-2*(u-1)/(1+u)
  have hd (u : ℝ) (hu : 0 < u) : HasDerivAt f ((1-u)^2/(u*(1+u)^2)) u := by
    have h := hasDerivAt_id' u
    convert! ((hasDerivAt_log hu.ne').sub
      (((h.sub_const 1).const_mul 2).div (h.const_add 1) (by positivity))) using 1
    field_simp
    ring
  have h : MonotoneOn f (Ioi 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi _)
      (fun u hu => (hd u hu).continuousAt.continuousWithinAt)
      (fun u hu => (hd u (interior_subset hu)).differentiableAt.differentiableWithinAt)
    intro u hu
    have hu' : 0 < u := interior_subset hu
    rw [(hd u hu').deriv]
    positivity
  have h1 := h hr (show (0:ℝ) < 1 by norm_num) hr'
  have h2 : log r ≤ 2*(r-1)/(1+r) := by simpa [f] using h1
  rw [le_div_iff₀ (by positivity)] at h2 ⊢
  linarith only [mul_le_mul_of_nonneg_left h2 hr.le]

private theorem kernel_tangent (hd : 0 < d) (v : ℝ) (hx : 0 < x) (hy : 0 < y) (hr : 0 < r) :
    K d y v * (r*(1+(-d/y-v)*(x-y))-r*log r) ≤ K d x v := by
  let u := (log x-log y)*(-d)-(x-y)*v
  have he : K d x v = K d y v * exp u := by
    unfold K u
    rw [rpow_def_of_pos hx,rpow_def_of_pos hy,← exp_add,← exp_add,← exp_add]
    congr 1; ring
  rw [he]
  apply mul_le_mul_of_nonneg_left _ (by unfold K;positivity)
  have hl := log_le_sub_one_of_pos (div_pos hx hy)
  rw [log_div hx.ne' hy.ne'] at hl
  have ha : (-d/y-v)*(x-y) ≤ u := by
    unfold u
    simp only [div_eq_mul_inv] at hl ⊢
    linarith only [mul_le_mul_of_nonpos_right hl (neg_nonpos.mpr hd.le),
      congrArg (fun a => d*a) (mul_inv_cancel₀ hy.ne')]
  have hh := mul_le_mul_of_nonneg_left (add_one_le_exp (u-log r)) hr.le
  rw [exp_sub,exp_log hr,mul_div_cancel₀ _ hr.ne'] at hh
  linarith only [hh,mul_le_mul_of_nonneg_left ha hr.le]

def tax (x y z : ℝ) := (z-x)^2/((z+x)*(z+2*x+y))

def chord (x y z l m u : ℝ) := (z-y)*(l-m)+(y-x)*(u-m)
def mass (x y z : ℝ) := (z-y)*(y-x)/(z-x)

theorem kernel_error (hd : 0 < d) (v : ℝ) (hx : 0 < x) (h : x < y) (h' : y < z) :
    0 ≤ chord x y z (K d (x^2) v) (K d (y^2) v) (K d (z^2) v) +
      mass x y z * tax x y z * K d (y^2) v := by
  have hy := hx.trans h
  have hz := hy.trans h'
  let a := (z+y)/(z+x)
  let b := (x+y)/(z+x)
  let c := (z+x)/(z+2*x+y)
  have ha : 1 ≤ a := (one_le_div (by positivity)).mpr (by linarith)
  have hb : b ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hb0 : 0 < b := by unfold b; positivity
  have hc : 1/2 ≤ c := (le_div_iff₀ (by positivity)).mpr (by linarith)
  have he : 1/(1+b) = c := by unfold b c; field_simp; ring
  have h1 := (left_log ha).trans (show (a-1)^2/2 ≤ c*(a-1)^2 by
    linarith only [mul_le_mul_of_nonneg_right hc (sq_nonneg (a-1))])
  have h2 := right_log hb0 hb
  rw [div_eq_inv_mul,← one_div,he] at h2
  have h3 := kernel_tangent hd v (sq_pos_of_pos hx) (sq_pos_of_pos hy) (by linarith : 0 < a)
  have h4 := kernel_tangent hd v (sq_pos_of_pos hz) (sq_pos_of_pos hy) hb0
  have hk : 0 < K d (y^2) v := by unfold K;positivity
  have h5 : 0 ≤ K d (x^2) v-K d (y^2) v +
      K d (y^2) v * (c*(a-1)^2-a*(-d/y^2-v)*(x^2-y^2)) := by
    linarith only [h3,mul_le_mul_of_nonneg_left h1 hk.le]
  have h6 : 0 ≤ K d (z^2) v-K d (y^2) v +
      K d (y^2) v * (c*(b-1)^2-b*(-d/y^2-v)*(z^2-y^2)) := by
    linarith only [h4,mul_le_mul_of_nonneg_left h2 hk.le]
  have h7 : (z-y)*(c*(a-1)^2-a*(-d/y^2-v)*(x^2-y^2))+
      (y-x)*(c*(b-1)^2-b*(-d/y^2-v)*(z^2-y^2)) = mass x y z * tax x y z := by
    have hxz : 0 < z-x := by linarith
    unfold a b c mass tax
    generalize -d/y^2-v = k
    field_simp
    ring
  unfold chord
  rw [← h7]
  linarith only [mul_nonneg (sub_nonneg.mpr h'.le) h5,mul_nonneg (sub_nonneg.mpr h.le) h6]
end EK.SqrtChord

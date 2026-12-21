import EvenKhintchine.SlicePower
import Mathlib.Analysis.MeanInequalities

noncomputable section
namespace EK.Slice
open Real Set

variable {q s x y : ℝ}

theorem support_rpow {v f : ℝ} (hq : 0 ≤ q) (hu : q ≤ 1) (hv : 0 < 1-v) (hf : 0 ≤ f) :
    3*f^2-2*(1-(1-q/2)*v)*f^3 ≤ (1-v)^(q-2) := by
  let z := (1-v)^(1-q/2)
  have hz : 0 < z := by unfold z;positivity
  have hz' : z ≤ 1-(1-q/2)*v := by
    have h := geom_mean_le_arith_mean2_weighted (show 0 ≤ 1-q/2 by linarith)
      (show 0 ≤ q/2 by linarith) hv.le zero_le_one (by ring)
    rw [one_rpow,mul_one] at h
    unfold z;linarith only [h]
  have he : (1-v)^(q-2) * z^2 = 1 := by
    unfold z
    rw [← rpow_mul_natCast hv.le,← rpow_add hv]
    norm_num
    rw [show q-2+(1-q/2)*2=0 by ring,rpow_zero]
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hz)
  rw [he]
  have h := mul_nonneg (sq_nonneg (z*f-1)) (show 0 ≤ 2*z*f+1 by positivity)
  linarith only [h,mul_le_mul_of_nonneg_right hz' (by positivity : 0 ≤ f^3*z^2)]

def kernel (a0 a1 a2 a3 a4 a5 a6 a7 x : ℝ) :=
  a0*x^0+a1*x^1+a2*x^2+a3*x^3+a4*x^4+a5*x^5+a6*x^6+a7*x^7

def integrated (a0 a1 a2 a3 a4 a5 a6 a7 y : ℝ) :=
  a0*(1*y^0)/1 +
  a1*(1*y^1)/5 +
  a2*(1*y^2+2*y^0)/15 +
  a3*(1*y^3+2*y^1)/35 +
  a4*(1*y^4+2*y^2+3*y^0)/70 +
  a5*(1*y^5+2*y^3+3*y^1)/126 +
  a6*(1*y^6+2*y^4+3*y^2+4*y^0)/210 +
  a7*(1*y^7+2*y^5+3*y^3+4*y^1)/330

def primitive (b c a0 a1 a2 a3 a4 a5 a6 a7 : ℝ) : Jet b :=
    (powerTerm b (c*a0/1) 0).plus (
    (powerTerm b (c*a1/5) 1).plus (
    (powerTerm b (c*a2/15) 2).plus (
    (powerTerm b (c*a3/35) 3).plus (
    (powerTerm b (c*a4/70) 4).plus (
    (powerTerm b (c*a5/126) 5).plus (
    (powerTerm b (c*a6/210) 6).plus (
    (powerTerm b (c*a7/330) 7))))))))

set_option maxHeartbeats 1200000 in
theorem primitive_fourth (b c a0 a1 a2 a3 a4 a5 a6 a7 x : ℝ) :
    (primitive b c a0 a1 a2 a3 a4 a5 a6 a7).j x = 24*c*kernel a0 a1 a2 a3 a4 a5 a6 a7 x := by
  simp only [primitive,Jet.plus,powerTerm,kernel]
  norm_num
  ring

set_option maxHeartbeats 2400000 in
theorem primitive_error (b c a0 a1 a2 a3 a4 a5 a6 a7 y : ℝ) :
    let r := primitive b c a0 a1 a2 a3 a4 a5 a6 a7
    r.f y-r.herm y = c*weight y*integrated a0 a1 a2 a3 a4 a5 a6 a7 y := by
  simp only [primitive,Jet.herm,Jet.plus,powerTerm,Jet.mean,Jet.first,Jet.second,Jet.thirdCoeff,
    weight,basis,integrated]
  norm_num
  ring

theorem curve_support (hq : 0 < q) (hu : q ≤ 1) (hs : 0 < s) (hv : s ≤ 1)
    (hy : s*y ≤ 1) (f : ℝ → ℝ) (hf : ∀ x, 0 ≤ f x)
    (a0 a1 a2 a3 a4 a5 a6 a7 : ℝ)
    (he : ∀ x, kernel a0 a1 a2 a3 a4 a5 a6 a7 x =
        3*(f x)^2-2*(1-(1-q/2)*(s*x))*(f x)^3)
    {P : ℝ} (hP : -(1-q)*integrated a0 a1 a2 a3 a4 a5 a6 a7 y ≤ P) :
    |1-s*y|^(q+2) ≤ (curve hq hs).herm y + factor q*s^4*weight y*P := by
  let c := -factor q*(1-q)*s^4
  let a := primitive (1/s) c a0 a1 a2 a3 a4 a5 a6 a7
  have hh : 1 ≤ 1/s := (le_div_iff₀ hs).mpr (by linarith)
  have h0 := factor_pos hq
  have hd := sub_nonneg.mpr hu
  have hi (t) (ht : t < 1/s) : (curve hq hs).j t ≤ a.j t := by
    have h := support_rpow hq.le hu (base_pos hs ht) (hf t)
    rw [show a.j t=24*c*kernel a0 a1 a2 a3 a4 a5 a6 a7 t from primitive_fourth ..,he]
    simp only [curve,c]
    linarith only [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ factor q*(1-q)*s^4)]
  have hr := (curve hq hs).residual a hh hi (y:=y) ((le_div_iff₀ hs).mpr (by rwa [mul_comm]))
  rw [abs_of_nonneg (sub_nonneg.mpr hy)]
  apply hr.trans
  apply add_le_add_right
  unfold a
  rw [primitive_error]
  have hw : 0 ≤ weight y := sq_nonneg _
  unfold c
  linarith only [mul_le_mul_of_nonneg_left hP (by positivity : 0 ≤ factor q*s^4*weight y)]

end EK.Slice

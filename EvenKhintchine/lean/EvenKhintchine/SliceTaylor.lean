import EvenKhintchine.SlicePade

noncomputable section
namespace EK.Slice
open Real Set

variable {q x : ℝ}

def slope (q x : ℝ) :=
  1-(q+1)*x+(q+1)*q*x^2/2+(q+1)*q*(1-q)*x^3/6

def cubic (q x : ℝ) := 1-(q+2)*x+(q+1)*(q+2)*x^2/2-4*factor q*x^3
def fourth (q x : ℝ) := cubic q x-factor q*(1-q)*x^4

set_option maxHeartbeats 1500000 in
theorem slope_lo (hq : 0 < q) (hu : q < 1) (hx : x ≤ 1/3) :
    slope q x ≤ (1-x)^(q+1) := by
  have h0 : 0 < 1-x := by linarith
  have hd := sub_pos.mpr hu
  have hd' : 1-q ≤ 1 := by linarith
  have ht := denom_pos hd.le hd' h0.le
  rcases le_total (slope q x) 0 with h|h
  · exact h.trans (by positivity)
  apply le_of_mul_le_mul_right _ (show 0 < (1-x)^(1-q) by positivity)
  rw [← rpow_add h0,show q+1+(1-q)=2 by ring,rpow_two]
  apply le_trans (mul_le_mul_of_nonneg_left (pade_upper hd hd' h0.le) h)
  have he : ((1-x)^2 - slope q x*pade (1-q) (1-x))*denom (1-q) (1-x) =
      q*x^4*(2-q)*(1-q)*(q+1)*(1-(1-q)*x)/6 := by
    unfold pade
    field_simp
    unfold slope denom
    ring
  have h1 : 0 ≤ 2-q := by linarith
  have h2 : 0 ≤ 1-(1-q)*x := by nlinarith
  apply sub_nonneg.mp
  exact nonneg_of_mul_nonneg_left (le_trans (by positivity) he.ge) ht

set_option maxHeartbeats 1200000 in
theorem slope_hi (hq : 0 < q) (hu : q < 1) (hx : x ≤ 1/3) :
    (1-x)^(q+1) ≤ slope q x+(q+1)*q*(1-q)*x^4/6 := by
  have h0 : 0 < 1-x := by linarith
  have hd := sub_pos.mpr hu
  have ht := denom_pos hq.le hu.le h0.le
  rw [rpow_add_one h0.ne']
  apply le_trans (mul_le_mul_of_nonneg_right (pade_upper hq hu.le h0.le) h0.le)
  have he : (pade q (1-x)*(1-x)-slope q x)*denom q (1-x) =
      q*x^4*(2-q)*(1-q)*(q+1)/3 := by
    unfold pade
    field_simp
    unfold slope denom
    ring
  have h1 : 2*(2-q) ≤ denom q (1-x) := by unfold denom;nlinarith
  apply le_of_mul_le_mul_right _ ht
  linarith only [he,mul_le_mul_of_nonneg_left h1
    (by positivity : 0 ≤ q*x^4*(1-q)*(q+1))]

theorem derivative_floor (hq : 0 < q) (hu : q < 1) (hx : x ≤ 1/3) :
    -(q+2)*slope q x-4*factor q*(1-q)*x^4 ≤ -(q+2)*(1-x)^(q+1) := by
  unfold factor
  linarith only [mul_le_mul_of_nonneg_left (slope_hi hq hu hx) (by positivity : 0 ≤ q+2)]

theorem fourth_deriv (q x : ℝ) :
    HasDerivAt (fourth q) (-(q+2)*slope q x) x := by
  have d := hasDerivAt_id' x
  convert! ((((d.const_mul (q+2)).const_sub 1).add
    (((d.pow 2).const_mul ((q+1)*(q+2))).div_const 2)).sub
    ((d.pow 3).const_mul (4*factor q))).sub ((d.pow 4).const_mul (factor q*(1-q))) using 1
  norm_num [slope,factor]
  ring

theorem fourth_anti (hq : 0 < q) (hu : q < 1) :
    AntitoneOn (fun x : ℝ => (1-x)^(q+2)-fourth q x) (Iic (1/3)) := by
  have hd (z : ℝ) : HasDerivAt (fun x : ℝ => (1-x)^(q+2)-fourth q x)
      ((q+2)*(slope q z-(1-z)^(q+1))) z := by
    convert! ((((hasDerivAt_id' z).const_sub 1).rpow_const
      (.inr (by linarith : 1 ≤ q+2))).sub (fourth_deriv q z)) using 1
    rw [show q+2-1=q+1 by ring];ring
  apply antitoneOn_of_deriv_nonpos (convex_Iic ..)
    (fun z _ => (hd z).continuousAt.continuousWithinAt)
    (fun z _ => (hd z).differentiableAt.differentiableWithinAt)
  intro z hz
  rw [(hd z).deriv]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr
    (slope_lo hq hu (show z ∈ Iic (1/3:ℝ) from interior_subset hz)))

theorem fourth_sides (hq : 0 < q) (hu : q < 1) {s : ℝ} (hs : 0 < s) (hv : s ≤ 1/3) :
    (1-s)^(q+2) ≤ fourth q s ∧ fourth q (-s) ≤ (1- -s)^(q+2) := by
  have h0 : (0:ℝ) ∈ Iic (1/3:ℝ) := by norm_num
  have h1 := fourth_anti hq hu h0 (show s ∈ Iic (1/3:ℝ) from hv) hs.le
  have h2 := fourth_anti hq hu (show -s ∈ Iic (1/3:ℝ) by simp;linarith) h0 (by linarith)
  have h3 : (1-(0:ℝ))^(q+2)-fourth q 0 = 0 := by simp [fourth,cubic]
  exact ⟨by linarith only [h1,h3],by linarith only [h2,h3]⟩

end EK.Slice

import EvenKhintchine.SlicePower

noncomputable section
namespace EK.Slice
open Real Set

variable {q r : ℝ}

def denom (q r : ℝ) := 6+2*(2-q)*(r-1)
def pade (q r : ℝ) := 1+q*(r-1)-3*q*(1-q)*(r-1)^2/denom q r

theorem denom_pos (hq : 0 ≤ q) (hu : q ≤ 1) (hr : 0 ≤ r) :
    0 < denom q r := by
  unfold denom
  nlinarith

def ratio (q r : ℝ) := pade q r * r^(-q)

def ratioD (q r : ℝ) := r^(-q-1)*(2*q*(2-q)*(1-q)*(q+1)/denom q r^2)*(r-1)^3

set_option maxHeartbeats 1400000 in
theorem deriv_ratio (hq : 0 < q) (hu : q ≤ 1) (hr : 0 < r) :
    HasDerivAt (ratio q) (ratioD q r) r := by
  have d := hasDerivAt_id' r
  have h := denom_pos hq.le hu hr.le
  have hd : HasDerivAt (denom q) (2*(2-q)*1) r :=
    ((d.sub_const 1).const_mul (2*(2-q))).const_add 6
  convert! ((((d.sub_const 1).const_mul q).const_add 1).sub
    ((((d.sub_const 1).pow 2).const_mul (3*q*(1-q))).div hd h.ne')).mul
    (d.rpow_const (p:=-q) (.inl hr.ne')) using 1
  simp only [Pi.pow_apply,Pi.sub_apply,Pi.div_apply,ratioD]
  rw [rpow_sub_one hr.ne']
  field_simp
  unfold denom
  ring

theorem pade_upper (hq : 0 < q) (hu : q ≤ 1) (hr : 0 ≤ r) : r^q ≤ pade q r := by
  rcases hr.eq_or_lt with rfl|hr
  · rw [zero_rpow hq.ne']
    have hd := denom_pos hq.le hu (le_refl (0:ℝ))
    unfold pade
    rw [sub_nonneg,div_le_iff₀ hd]
    unfold denom
    nlinarith
  have h0 : ratio q 1=1 := by simp [ratio,pade]
  have hp (z : ℝ) (hz : 0 < z) : 0 ≤ z^(-q-1)*(2*q*(2-q)*(1-q)*(q+1)/denom q z^2) := by
    have h1 := sub_nonneg.mpr hu
    have h2 : 0 ≤ 2-q := by linarith
    positivity
  have he : ratio q 1 ≤ ratio q r := by
    rcases le_total 1 r with h|h
    · have hd (z : ℝ) (hz : z ∈ Icc (1:ℝ) r) :=
        deriv_ratio hq hu (zero_lt_one.trans_le hz.1)
      have hm : MonotoneOn (ratio q) (Icc 1 r) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc ..)
          (fun z hz => (hd z hz).continuousAt.continuousWithinAt)
          (fun z hz => (hd z (interior_subset hz)).differentiableAt.differentiableWithinAt)
        intro z hz
        have ht := interior_subset hz
        rw [(hd z ht).deriv]
        exact mul_nonneg (hp z (zero_lt_one.trans_le ht.1)) (pow_nonneg (sub_nonneg.mpr ht.1) _)
      exact hm (left_mem_Icc.mpr h) (right_mem_Icc.mpr h) h
    have hd (z : ℝ) (hz : z ∈ Icc r 1) := deriv_ratio hq hu (hr.trans_le hz.1)
    have hm : AntitoneOn (ratio q) (Icc r 1) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc ..)
        (fun z hz => (hd z hz).continuousAt.continuousWithinAt)
        (fun z hz => (hd z (interior_subset hz)).differentiableAt.differentiableWithinAt)
      intro z hz
      have ht := interior_subset hz
      rw [(hd z ht).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (hp z (hr.trans_le ht.1))
        (by rw [pow_succ];exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (sub_nonpos.mpr ht.2))
    exact hm (left_mem_Icc.mpr h) (right_mem_Icc.mpr h) h
  rw [h0,ratio,rpow_neg hr.le,← div_eq_mul_inv,le_div_iff₀ (by positivity),one_mul] at he
  exact he

theorem two_power (hq : 0 < q) (hu : q ≤ 1) :
    1+q/2 ≤ (2:ℝ)^q ∧ (2:ℝ)^q ≤ 1+7/10*q+3/10*q^2 := by
  constructor
  · have h := neg_tangent (t:=1/2) (neg_nonpos.mpr hq.le) (by norm_num)
    rw [show (1:ℝ)-1/2=2⁻¹ by norm_num,inv_rpow (by norm_num),
      rpow_neg (by norm_num),inv_inv] at h
    linarith only [h]
  apply le_trans (pade_upper hq hu (by norm_num : (0:ℝ) ≤ 2))
  unfold pade
  rw [sub_le_comm,le_div_iff₀ (denom_pos hq.le hu (by norm_num))]
  unfold denom
  linarith only [mul_nonneg (sq_nonneg q) (sub_nonneg.mpr hu)]

end EK.Slice

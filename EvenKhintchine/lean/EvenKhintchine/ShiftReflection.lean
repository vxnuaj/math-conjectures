import EvenKhintchine.ShiftRolle

noncomputable section
namespace EK.Five
open Real Set
variable {p a z : ℝ}

theorem grad_reflection (ha : 0 ≤ a) (hp : 2 < p) (hz : 0 ≤ z) :
    2*a^(p-1) ≤ gradPower p (a+z)+gradPower p (a-z) := by
  let f := fun t => gradPower p (a+t)+gradPower p (a-t)
  have hd (t : ℝ) : HasDerivAt f ((p-1)*(|a+t|^(p-2)-|a-t|^(p-2))) t := by
    have h := hasDerivAt_id' t
    convert! ((gradPower_deriv hp (a+t)).comp t (h.const_add a)).add
      ((gradPower_deriv hp (a-t)).comp t (h.const_sub a)) using 1
    ring
  have hf : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
      (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t _ => (hd t).differentiableAt.differentiableWithinAt)
    intro t ht
    have h0 : 0 ≤ t := interior_subset ht
    rw [(hd t).deriv]
    have h1 : |a-t| ≤ |a+t| := by
      rw [abs_of_nonneg (add_nonneg ha h0)];exact abs_sub_le_iff.mpr ⟨by linarith,by linarith⟩
    exact mul_nonneg (by linarith) (sub_nonneg.mpr
      (rpow_le_rpow (abs_nonneg _) h1 (by linarith)))
  have hh := hf self_mem_Ici hz hz
  unfold f at hh
  rw [add_zero,sub_zero,gradPower_pos_formula hp ha,← two_mul] at hh
  exact hh

theorem reflection (ha : 0 ≤ a) (hp : 2 < p) (hz : 0 ≤ z) :
    |a-z|^p ≤ (a+z)^p - 2*p*a^(p-1)*z := by
  let f := fun t => |a+t|^p-|a-t|^p-2*p*a^(p-1)*t
  have hd (t : ℝ) : HasDerivAt f
      (p*(gradPower p (a+t)+gradPower p (a-t)-2*a^(p-1))) t := by
    have h := hasDerivAt_id' t
    convert! (((abs_power_deriv hp.le (a+t)).comp t (h.const_add a)).sub
      ((abs_power_deriv hp.le (a-t)).comp t (h.const_sub a))).sub
      (h.const_mul (2*p*a^(p-1))) using 1
    ring
  have hf : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
      (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t _ => (hd t).differentiableAt.differentiableWithinAt)
    intro t ht
    have h0 : 0 ≤ t := interior_subset ht
    rw [(hd t).deriv]
    exact mul_nonneg (by linarith) (sub_nonneg.mpr (grad_reflection ha hp h0))
  have hh := hf self_mem_Ici hz hz
  unfold f at hh
  rw [add_zero,sub_zero,abs_of_nonneg (add_nonneg ha hz)] at hh
  linarith only [hh]

end EK.Five

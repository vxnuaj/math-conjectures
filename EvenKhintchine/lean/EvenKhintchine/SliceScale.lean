import EvenKhintchine.SliceShape

noncomputable section
namespace EK.Slice
open Set

def obj (f : ℝ → ℝ) (x : ℝ) := weight x*f x/x^4

theorem obj_mono (f g : ℝ → ℝ) (h : ∀ y, HasDerivAt f (g y) y) {t y : ℝ}
    (ht : 1 ≤ t) (hy : t ≤ y) (hg : ∀ z ∈ Icc t y, 0 ≤ qderiv f g z) : obj f t ≤ obj f y := by
  have hd (z : ℝ) (hz : z ∈ Icc t y) :
      HasDerivAt (obj f) ((z^2-1)*qderiv f g z/z^5) z := by
    have h0 : 0 < z := zero_lt_one.trans_le (ht.trans hz.1)
    have d := hasDerivAt_id' z
    convert! (((((d.pow 2).sub_const 1).pow 2).mul (h z)).div (d.pow 4)
      (by simp only [Pi.pow_apply];positivity)) using 1
    norm_num [Pi.pow_apply,qderiv]
    field_simp
    ring
  have hm : MonotoneOn (obj f) (Icc t y) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc ..)
      (fun z hz => (hd z hz).continuousAt.continuousWithinAt)
      (fun z hz => (hd z (interior_subset hz)).differentiableAt.differentiableWithinAt)
    intro z hz
    have ha := interior_subset hz
    have h0 := ht.trans ha.1
    rw [(hd z ha).deriv]
    exact div_nonneg (mul_nonneg (sub_nonneg.mpr (one_le_pow₀ h0)) (hg z ha))
      (pow_nonneg (zero_le_one.trans h0) _)
  exact hm (left_mem_Icc.mpr hy) (right_mem_Icc.mpr hy) hy

variable {y t : ℝ}

theorem upper_mono (l : Bool) (ht : 1 ≤ t) (hy : t ≤ y) :
    obj (upperQ l) t ≤ obj (upperQ l) y := by
  cases l
  · exact obj_mono _ _ shortB_deriv ht hy (fun _ hz => shortB_slope _ (ht.trans hz.1))
  · exact obj_mono _ _ longB_deriv ht hy (fun _ hz => longB_slope _ (ht.trans hz.1))

theorem lower_mono (l : Bool) (ht : 1 ≤ t) (hy : t ≤ y) (hb : y ≤ 3) :
    obj (lowerQ l) t ≤ obj (lowerQ l) y := by
  cases l
  · exact obj_mono _ _ shortA_deriv ht hy
      (fun _ hz => shortA_slope _ (ht.trans hz.1) (hz.2.trans hb))
  · exact obj_mono _ _ longA_deriv ht hy
      (fun _ hz => longA_slope _ (ht.trans hz.1) (hz.2.trans hb))

theorem roof (l : Bool) (hy : 3 ≤ y) :
    291/200 ≤ obj (lowerQ l) 3 ∧ obj (lowerQ l) 3 ≤ obj (lowerQ l) y := by
  have h0 : 0 < y := by linarith
  constructor
  · cases l <;> norm_num [obj,weight,lowerQ,lowerPoly,shortA,longA]
  rw [obj,obj,le_div_iff₀ (by positivity)]
  cases l
  · exact sub_nonneg.mp (shortA_beyond y hy)
  · exact sub_nonneg.mp (longA_beyond y hy)

theorem lower_extend (l : Bool) (ht : 1 ≤ t) (hy : t ≤ y) (hb : t ≤ 3) :
    obj (lowerQ l) t ≤ obj (lowerQ l) y := by
  rcases le_total y 3 with h|h
  · exact lower_mono l ht hy h
  exact (lower_mono l ht hb le_rfl).trans (roof l h).2

end EK.Slice

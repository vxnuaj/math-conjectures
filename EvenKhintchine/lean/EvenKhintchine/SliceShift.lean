import EvenKhintchine.SliceRadius

noncomputable section
namespace EK.Slice
open Set Real
variable {q y s : ℝ}

def adjusted (hq : 0 < q) :=
  (curve hq zero_lt_one).plus (powerTerm (1/1) (factor q*(1-q)/4) 0)

theorem shifted_shape (hq : 0 < q) (hu : q ≤ 1) (z : ℝ) (hz : z ∈ Ioo (0:ℝ) 1) :
    skew (adjusted hq).i z ≤ 0 := by
  have hh : AntitoneOn (adjusted hq).i (Icc (-z) z) := by
    have hd (t : ℝ) (ht : t ∈ Icc (-z) z) :=
      (adjusted hq).di t (by linarith [ht.2,hz.2])
    apply antitoneOn_of_deriv_nonpos (convex_Icc ..)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    intro t ht
    have ht' := interior_subset ht
    have ha : 1/4 ≤ (1-t)^(q-2) := by
      have h := rpow_le_rpow_of_nonpos (by linarith [ht'.2,hz.2] : 0 < 1-t)
        (show 1-t ≤ 2 by linarith [ht'.1,hz.2]) (show q-2 ≤ 0 by linarith)
      apply le_trans _ h
      have h' := rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
        (show -(2:ℝ) ≤ q-2 by linarith)
      rw [rpow_neg (by norm_num),rpow_two] at h'
      norm_num at h'
      linarith only [h']
    rw [(hd t ht').deriv]
    simp only [adjusted,Jet.plus,powerTerm,curve,one_mul,one_pow,mul_one,pow_zero]
    push_cast
    linarith only [mul_le_mul_of_nonneg_left ha
      (mul_nonneg (factor_pos hq).le (sub_nonneg.mpr hu))]
  have h0 : -z ≤ z := by linarith [hz.1]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr
    (hh (left_mem_Icc.mpr h0) (right_mem_Icc.mpr h0) h0)) (by norm_num)

theorem shifted_high (hq : 0 < q) (hu : q ≤ 1) (z : ℝ) (hz : z ∈ Ioo (0:ℝ) 1) :
    skew (adjusted hq).j z ≤ 0 := by
  have h := rpow_le_rpow_of_nonpos (show 0 < 1-z by linarith [hz.2])
    (show 1-z ≤ 1- -z by linarith [hz.1]) (show q-2 ≤ 0 by linarith)
  simp only [skew,adjusted,Jet.plus,powerTerm,curve,one_mul,one_pow,mul_one,pow_zero]
  linarith only [mul_le_mul_of_nonneg_left h (mul_nonneg (factor_pos hq).le (sub_nonneg.mpr hu))]

theorem radial_plus (hq : 0 < q) (hs : 0 < s) (y : ℝ) :
    radial (adjusted hq) (s*y) s = (curve hq hs).herm y +
      factor q*(1-q)/4*((s*y)^4-s^4*weight y) := by
  rw [← radial_curve]
  simp only [adjusted,Jet.plus,powerTerm,radial,sym,skew,weight]
  norm_num
  field_simp
  ring

theorem curve_shift (hq : 0 < q) (hu : q ≤ 1) (hs : 0 < s) (hv : s ≤ 1)
    (hy : 1 ≤ s*y) :
    (curve hq zero_lt_one).herm (s*y) + factor q*(1-q)/4*(s^4*weight y-weight (s*y)) ≤
      (curve hq hs).herm y := by
  have h := radial_mono (adjusted hq) (shifted_shape hq hu) (shifted_high hq hu) hs hv hy
  have hh := radial_plus hq zero_lt_one (s*y)
  rw [one_mul,one_pow,one_mul] at hh
  rw [hh,radial_plus hq hs] at h
  linarith only [h]

end EK.Slice

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

noncomputable section
open Set Real
namespace EK

private lemma rise {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ) (hc : ContinuousOn f (Icc a b))
    (hd : ∀ x ∈ Ioo a b, ∃ d, HasDerivAt f d x ∧ 0 ≤ d) : f a ≤ f b := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc a b) hc _ _ (left_mem_Icc.mpr hab)
    (right_mem_Icc.mpr hab) hab
  · rw [interior_Icc]
    exact fun x hx => (hd x hx).choose_spec.1.differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro x hx
    obtain ⟨d,h,g⟩ := hd x hx
    rwa [h.deriv]

private lemma plusD (r x : ℝ) (hx : 0 < 1+x) :
    HasDerivAt (fun u : ℝ => (1+u)^r) (r*(1+x)^(r-1)) x := by
  simpa using ((hasDerivAt_id' x).const_add 1).rpow_const (p:=r) (Or.inl hx.ne')
private lemma minusD (r x : ℝ) (hx : 0 < 1-x) :
    HasDerivAt (fun u : ℝ => (1-u)^r) (-r*(1-x)^(r-1)) x := by
  simpa using ((hasDerivAt_id' x).const_sub 1).rpow_const (p:=r) (Or.inl hx.ne')

variable {q x : ℝ}

private lemma mid (h0 : 0 ≤ x) (h1 : x < 1) {r : ℝ} (hr : r ≤ 0) :
    2 ≤ (1+x)^r + (1-x)^r := by
  have h2 : 0 < 1-x := by linarith
  have h3 : 0 < 1+x := by linarith
  have h4 := Real.rpow_le_rpow_of_nonpos (mul_pos h3 h2)
    (show (1+x)*(1-x) ≤ 1 by nlinarith) hr
  rw [Real.one_rpow,Real.mul_rpow h3.le h2.le] at h4
  have ha := Real.rpow_pos_of_pos h3 r
  have hb := Real.rpow_pos_of_pos h2 r
  nlinarith [sq_nonneg ((1+x)^r-(1-x)^r)]

private lemma concave_diff (hq : 0 < q) (ht : q < 1) (hx : 0 ≤ x) (hy : x < 1) :
    2*q*(1-q)*x ≤ q*((1-x)^(q-1) - (1+x)^(q-1)) := by
  let f := fun u : ℝ => q*((1-u)^(q-1) - (1+u)^(q-1)) - 2*q*(1-q)*u
  have hc : ContinuousOn f (Icc 0 x) := by
    unfold f
    intro u hu
    obtain ⟨ha,hb⟩ := hu
    exact ((((minusD (q-1) u (by linarith)).sub (plusD (q-1) u (by linarith))).const_mul q).sub
      ((hasDerivAt_id' u).const_mul (2*q*(1-q)))).continuousAt.continuousWithinAt
  have hh := rise hx f hc (by
    intro u hu
    obtain ⟨ha,hb⟩ := hu
    have hd := (((minusD (q-1) u (by linarith)).sub (plusD (q-1) u (by linarith))).const_mul q).sub
      ((hasDerivAt_id' u).const_mul (2*q*(1-q)))
    refine ⟨_,hd,?_⟩
    have hm := mid ha.le (show u < 1 by linarith) (show q-1-1 ≤ 0 by linarith)
    linarith only [mul_le_mul_of_nonneg_left hm (show 0 ≤ q*(1-q) by
      exact mul_nonneg hq.le (by linarith))])
  simp [f] at hh
  linarith

private lemma concave_sum (hq : 0 < q) (ht : q < 1) (hx : 0 ≤ x) (hy : x ≤ 1) :
    (1+x)^q + (1-x)^q ≤ 2-q*(1-q)*x^2 := by
  let f := fun u : ℝ => 2-q*(1-q)*u^2 - ((1+u)^q+(1-u)^q)
  have hh := rise hx f (by unfold f; apply Continuous.continuousOn; fun_prop (disch := positivity)) (by
    intro u hu
    obtain ⟨ha,hb⟩ := hu
    have hd := ((((hasDerivAt_id' u).fun_pow 2).const_mul (q*(1-q))).const_sub 2).sub
      ((plusD q u (by linarith)).add (minusD q u (by linarith)))
    refine ⟨_,hd,?_⟩
    norm_num
    linarith [concave_diff hq ht ha.le (by linarith)])
  simp [f] at hh
  linarith

def coeff (q : ℝ) := q*(5+q^2)/6

private lemma outer_diff (hq : 0 < q) (ht : q < 1) (hx : 0 ≤ x) (hy : x ≤ 1) :
    (1+x)^(q+1) - (1-x)^(q+1) ≤ 2*(q+1)*x - q*(1-q^2)/3*x^3 := by
  let f := fun u : ℝ => 2*(q+1)*u-q*(1-q^2)/3*u^3 - ((1+u)^(q+1)-(1-u)^(q+1))
  have hh := rise hx f (by unfold f; apply Continuous.continuousOn; fun_prop (disch := positivity)) (by
    intro u hu
    obtain ⟨ha,hb⟩ := hu
    have hd := (((hasDerivAt_id' u).const_mul (2*(q+1))).sub
      (((hasDerivAt_id' u).fun_pow 3).const_mul (q*(1-q^2)/3))).sub
      ((plusD (q+1) u (by linarith)).sub (minusD (q+1) u (by linarith)))
    refine ⟨_,hd,?_⟩
    norm_num
    linarith only [mul_le_mul_of_nonneg_left (concave_sum hq ht ha.le (by linarith))
      (show 0 ≤ q+1 by linarith)])
  simp [f] at hh
  linarith

private lemma outer_tangent (hq : 0 < q) (ht : q < 1) (hx : 1 ≤ x) :
    (1+q)*x^q - q*(1-q^2)/6*x^(q-2) ≤ 1 + coeff q*x^2 := by
  have hxp : 0 < x := by linarith
  have ha := rpow_one_add_le_one_add_mul_self (show -1 ≤ x - 1 by linarith) hq.le ht.le
  rw [add_sub_cancel] at ha
  have hb := one_add_mul_self_le_rpow_one_add (show -1 ≤ x⁻¹-1 by
    linarith [inv_pos.mpr hxp]) (show 1 ≤ 2-q by linarith)
  rw [add_sub_cancel, Real.inv_rpow hxp.le, ← Real.rpow_neg hxp.le, neg_sub] at hb
  have hlin : 1+(2-q)*(1-x) ≤ x^(q-2) := by
    apply le_trans _ hb
    have hx' : 1-x ≤ x⁻¹-1 := by
      field_simp
      nlinarith [sq_nonneg (x-1)]
    gcongr
    linarith
  have hm : 0 ≤ q*(1-q^2)/6 := by nlinarith [mul_nonneg hq.le (show 0 ≤ 1-q^2 by nlinarith)]
  unfold coeff
  have he := mul_nonneg (show 0 ≤ q*(2-q)*(1-q)^2 by
    exact mul_nonneg (mul_nonneg hq.le (by linarith)) (sq_nonneg _)) (sub_nonneg.mpr hx)
  linarith only [mul_le_mul_of_nonneg_left ha (show 0 ≤ 1+q by linarith),
    mul_le_mul_of_nonneg_left hlin hm, he,
    mul_nonneg (show 0 ≤ q*(5+q^2) by positivity) (sq_nonneg (x-1))]

theorem outer (hq : 0 < q) (ht : q < 1) (hx : 1 ≤ x) :
    ((x+1)^(q+1) - (x-1)^(q+1))/2 ≤ 1 + coeff q*x^2 := by
  have hxp : 0 < x := by linarith
  have hy := inv_le_one_of_one_le₀ hx
  have hd := outer_diff hq ht (inv_nonneg.mpr hxp.le) hy
  have hl := mul_le_mul_of_nonneg_left hd (Real.rpow_nonneg hxp.le (q+1))
  rw [mul_sub, ← Real.mul_rpow hxp.le (by positivity),
    ← Real.mul_rpow hxp.le (by linarith), mul_add, mul_sub, mul_inv_cancel₀ hxp.ne',mul_one] at hl
  rw [Real.rpow_add_one hxp.ne'] at hl
  apply le_trans _ (outer_tangent hq ht hx)
  rw [Real.rpow_sub hxp, Real.rpow_two]
  field_simp at hl ⊢
  linarith


private def g (q u : ℝ) := ((1+u)^(q+1)+(1-u)^(q+1))/2
private def gp (q u : ℝ) := (q+1)*((1+u)^q-(1-u)^q)/2
private def gpp (q u : ℝ) := (q+1)*q*((1+u)^(q-1)+(1-u)^(q-1))/2

private lemma gd (ha : 0 ≤ x) (hb : x < 1) :
    HasDerivAt (g q) (gp q x) x := by
  have h := ((plusD (q+1) x (by linarith)).add (minusD (q+1) x (by linarith))).div_const 2
  simp only [add_sub_cancel_right] at h
  convert! h using 1
  unfold gp
  ring

private lemma gpd (ha : 0 ≤ x) (hb : x < 1) :
    HasDerivAt (gp q) (gpp q x) x := by
  have h := (((plusD q x (by linarith)).sub (minusD q x (by linarith))).const_mul (q+1)).div_const 2
  convert! h using 1
  unfold gpp
  ring

private lemma gppd (hq : 0 < q) (ht : q < 1) (ha : 0 ≤ x) (hb : x < 1) :
    ∃ d, HasDerivAt (gpp q) d x ∧ 0 ≤ d := by
  have h := (((plusD (q-1) x (by linarith)).add (minusD (q-1) x (by linarith))).const_mul
    ((q+1)*q)).div_const 2
  refine ⟨_,h,?_⟩
  have hh := Real.rpow_le_rpow_of_nonpos (show 0 < 1-x by linarith)
    (show 1-x ≤ 1+x by linarith) (show q-1-1 ≤ 0 by linarith)
  apply div_nonneg _ (by norm_num)
  apply mul_nonneg (by positivity)
  linarith only [mul_le_mul_of_nonpos_left hh (show q-1 ≤ 0 by linarith)]

private lemma innerA (hq : 0 < q) (ht : q < 1) (ha : 0 ≤ x) (hb : x < 1) :
    0 ≤ x * gpp q x - gp q x := by
  let f := fun u => u * gpp q u - gp q u
  have hf : ∀ u ∈ Icc 0 x, ∃ d, HasDerivAt f d u ∧ 0 ≤ d := by
    intro u hu
    obtain ⟨ha,hb⟩ := (show 0 ≤ u ∧ u < 1 from ⟨hu.1,hu.2.trans_lt hb⟩)
    obtain ⟨d,hd,hpos⟩ := gppd hq ht ha hb
    exact ⟨_, ((hasDerivAt_id' u).mul hd).sub (gpd ha hb),by linarith [mul_nonneg ha hpos]⟩
  have he := rise ha f (fun u hu => (hf u hu).choose_spec.1.continuousAt.continuousWithinAt)
    (fun u hu => hf u (Ioo_subset_Icc_self hu))
  simpa [f,gp] using he

private lemma innerB (hq : 0 < q) (ht : q < 1) (ha : 0 ≤ x) (hb : x < 1) :
    0 ≤ x * gp q x - 2*(g q x - 1) := by
  let f := fun u => u * gp q u - 2*(g q u - 1)
  have hf : ∀ u ∈ Icc 0 x, ∃ d, HasDerivAt f d u ∧ 0 ≤ d := by
    intro u hu
    have hu' := hu.2.trans_lt hb
    refine ⟨_, ((hasDerivAt_id' u).mul (gpd hu.1 hu')).sub
      (((gd hu.1 hu').sub_const 1).const_mul 2),?_⟩
    linarith [innerA hq ht hu.1 hu']
  have he := rise ha f (fun u hu => (hf u hu).choose_spec.1.continuousAt.continuousWithinAt)
    (fun u hu => hf u (Ioo_subset_Icc_self hu))
  have hg : g q 0 = 1 := by norm_num [g]
  simpa [f,hg] using he

theorem inner (hq : 0 < q) (ht : q < 1) (ha : 0 ≤ x) (hb : x ≤ 1) :
    ((1+x)^(q+1)+(1-x)^(q+1))/2 ≤ 1 + coeff q*x^2 := by
  rcases ha.eq_or_lt with h|ha
  · subst x; norm_num
  let f := fun u => (g q u - 1) / u^2
  have hc : ContinuousOn f (Icc x 1) := by
    have hg : Continuous (g q) := by unfold g; fun_prop (disch := positivity)
    exact (hg.continuousOn.sub continuousOn_const).div (continuousOn_id.pow 2)
      (fun u hu => pow_ne_zero _ (ha.trans_le hu.1).ne')
  have hh := rise hb f hc (by
    intro u hu
    have hu' := ha.trans hu.1
    refine ⟨_, ((gd (q:=q) hu'.le hu.2).sub_const 1).fun_div ((hasDerivAt_id' u).fun_pow 2)
      (by positivity), ?_⟩
    apply div_nonneg _ (sq_nonneg _)
    norm_num
    linarith only [mul_nonneg hu'.le (innerB hq ht hu'.le hu.2)])
  unfold f at hh
  rw [one_pow,div_one,div_le_iff₀ (by positivity)] at hh
  have hi := outer hq ht (le_refl 1)
  have h1 : g q 1 ≤ 1+coeff q := by
    simpa [g, Real.zero_rpow (show q+1 ≠ 0 by linarith)] using hi
  change g q x ≤ _
  linarith only [hh,mul_le_mul_of_nonneg_right h1 (sq_nonneg x)]

end EK

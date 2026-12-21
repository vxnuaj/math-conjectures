import EvenKhintchine.Scalar
import EvenKhintchine.FrontSlope

noncomputable section
namespace EK.SqrtChord
open Real Set MeasureTheory Minor
variable {s u x p : ℝ}

private lemma sin_bound (hu : 0 ≤ u) : sin u-u*cos u ≤ u^3/3 := by
  let f := fun z : ℝ => z^3/3-sin z+z*cos z
  have hd (z : ℝ) : HasDerivAt f (z*(z-sin z)) z := by
    have h := hasDerivAt_id' z
    convert! ((((h.fun_pow 3).div_const 3).sub (hasDerivAt_sin z)).add
      (h.mul (hasDerivAt_cos z))) using 1
    ring
  have hm : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
      (fun z _ => (hd z).continuousAt.continuousWithinAt)
      (fun z _ => (hd z).differentiableAt.differentiableWithinAt)
    intro z hz
    have hz' : 0 ≤ z := interior_subset hz
    rw [(hd z).deriv]
    exact mul_nonneg hz' (sub_nonneg.mpr (sin_le hz'))
  have he := hm self_mem_Ici hu hu
  simp only [f,sin_zero,zero_mul,zero_pow (by decide : 3 ≠ 0),zero_div] at he
  linarith

private lemma log_barrier (hs : 6 ≤ s) (hu : 0 ≤ u) (hl : 0 < 1-s*u^4/10) :
    log (1-s*u^4/10)-s*u^2/2 ≤ s*log (cos u) := by
  let f := fun z : ℝ => log (1-s*z^4/10)-s*z^2/2-s*log (cos z)
  have hpos (z : ℝ) (hz : z ∈ Icc 0 u) : 0 < 1-s*z^4/10 ∧ 0 < cos z := by
    have h1 : 0 < 1-s*z^4/10 := by
      linarith only [hl,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz.1 hz.2 4)
        (show 0 ≤ s by linarith)]
    refine ⟨h1,?_⟩
    nlinarith only [h1,one_sub_sq_div_two_le_cos (x:=z),sq_nonneg (z^2-1),
      mul_le_mul_of_nonneg_right hs (show 0 ≤ z^4 by positivity)]
  have hd (z : ℝ) (hz : z ∈ Icc 0 u) : HasDerivAt f
      (s*((sin z-z*cos z)/cos z - (2*z^3/5)/(1-s*z^4/10))) z := by
    obtain ⟨h1,h2⟩ := hpos z hz
    have h := hasDerivAt_id' z
    convert! ((((((h.fun_pow 4).const_mul s).div_const 10).const_sub 1).log h1.ne').sub
      (((h.fun_pow 2).const_mul s).div_const 2)).sub
      (((hasDerivAt_cos z).log h2.ne').const_mul s) using 1
    field_simp
    ring
  have hm : AntitoneOn f (Icc 0 u) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc ..)
      (fun z hz => (hd z hz).continuousAt.continuousWithinAt)
      (fun z hz => (hd z (interior_subset hz)).differentiableAt.differentiableWithinAt)
    intro z hz
    have hz' := interior_subset hz
    obtain ⟨h1,h2⟩ := hpos z hz'
    rw [(hd z hz').deriv]
    refine mul_nonpos_of_nonneg_of_nonpos (by linarith) (sub_nonpos.mpr ?_)
    rw [div_le_div_iff₀ h2 h1]
    refine (mul_le_mul_of_nonneg_right (sin_bound hz'.1) h1.le).trans ?_
    have h3 : 5*(1-s*z^4/10) ≤ 6*cos z := by
      linarith only [one_sub_sq_div_two_le_cos (x:=z),sq_nonneg (z^2-1/2),
        mul_le_mul_of_nonneg_right hs (show 0 ≤ z^4 by positivity)]
    linarith only [mul_le_mul_of_nonneg_left h3 (pow_nonneg hz'.1 3)]
  have he := hm (left_mem_Icc.mpr hu) (right_mem_Icc.mpr hu) hu
  simpa [f,sub_nonpos] using he

theorem gaussian_barrier (hs : 6 ≤ s) (hx : 0 < x) :
    gauss x - wave s x ^ 2 ≤ gauss x * x^4/(10*s) := by
  have hs0 : 0 < s := by linarith
  let u := x/√s
  have hu : 0 ≤ u := by unfold u; positivity
  have h1 : s*u^2 = x^2 := by unfold u;rw [div_pow,sq_sqrt hs0.le,mul_div_cancel₀ _ hs0.ne']
  have h2 : s*u^4/10 = x^4/(10*s) := by
    rw [show x^4=(x^2)^2 by ring,← h1]; field_simp
  rw [sub_le_comm,mul_div_assoc,← h2,← mul_one_sub]
  rcases le_or_gt (1-s*u^4/10) 0 with hl|hl
  · exact (mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le hl).trans (sq_nonneg _)
  have hc : 0 < cos u := by
    nlinarith only [hl,one_sub_sq_div_two_le_cos (x:=u),sq_nonneg (u^2-1),
      mul_le_mul_of_nonneg_right hs (show 0 ≤ u^4 by positivity)]
  have h := exp_le_exp.mpr (log_barrier hs hu hl)
  rw [h1,sub_eq_neg_add,exp_add,exp_log hl,mul_comm s (log (cos u)),← rpow_def_of_pos hc] at h
  unfold wave
  rw [← rpow_mul_natCast (abs_nonneg _),show s/2*(↑(2:ℕ):ℝ)=s by push_cast;ring,
    abs_of_pos hc]
  simpa only [gauss,neg_div] using h


private theorem gaussian_integral (hp : 2 < p) (hd : delta p ≤ 1/16) :
    (∫ x in Ioi (0:ℝ), x^(3-p)*gauss x) ≤ 31/30 := by
  have hq : 15/8 ≤ 3-p+1 := by unfold delta at hd;linarith
  have h0 : -1 < 3-p := by linarith
  let f := fun x : ℝ => x^(3-p)*gauss x
  let g := fun x : ℝ => x * gauss x
  have he : (fun x : ℝ => gauss x) = fun x => exp (-(1/2)*x^2) := by
    ext x; unfold gauss;ring_nf
  have hi : IntegrableOn f (Ioi 0) := by
    unfold f
    simp_rw [he]
    exact integrableOn_rpow_mul_exp_neg_mul_sq (by norm_num) h0
  have hj : IntegrableOn g (Ioi 0) := by
    unfold g
    simp_rw [he]
    exact (integrable_mul_exp_neg_mul_sq (by norm_num)).integrableOn
  have hg : (∫ x in Ioi 0, g x) = 1 := by
    unfold g
    simp_rw [he]
    rw [Transition.firstGaussian (by norm_num)];norm_num
  have hu : (∫ x in Ioi 0, f x-g x) ≤ 1/30 := by
    have hk : IntegrableOn (fun x => f x-g x) (Ioi 0) := hi.sub hj
    have h1 := hk.mono_set (Ioc_subset_Ioi_self : Ioc (0:ℝ) 1 ⊆ Ioi 0)
    have h2 := hk.mono_set (Ioi_subset_Ioi (by norm_num : (0:ℝ) ≤ 1))
    rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0:ℝ) ≤ 1),
      setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi h1 h2]
    have hh : (∫ x in Ioi 1, f x-g x) ≤ 0 := by
      apply integral_nonpos_of_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have ht := rpow_le_rpow_of_exponent_le (show 1 ≤ x from le_of_lt hx)
        (show 3-p ≤ 1 by linarith)
      rw [rpow_one] at ht
      exact sub_nonpos.mpr (mul_le_mul_of_nonneg_right ht (exp_pos _).le)
    refine (add_le_of_nonpos_right hh).trans ?_
    have hr (b : ℝ) (hb : -1 < b) : IntegrableOn (fun t : ℝ => t^b) (Ioc 0 1) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (intervalIntegral.intervalIntegrable_rpow' hb)
    refine (setIntegral_mono_on h1 ((hr _ h0).sub (hr 1 (by norm_num))) measurableSet_Ioc ?_).trans ?_
    · intro t ht
      have ht' := rpow_le_rpow_of_exponent_ge ht.1 ht.2 (show 3-p ≤ 1 by linarith)
      simp only [Pi.sub_apply]
      rw [rpow_one] at ht' ⊢
      unfold f g
      rw [← sub_mul]
      exact mul_le_of_le_one_right (sub_nonneg.mpr ht') (exp_le_one_iff.mpr (by nlinarith))
    simp only [Pi.sub_apply]
    rw [integral_sub (hr _ h0) (hr 1 (by norm_num)),← intervalIntegral.integral_of_le zero_le_one,
      ← intervalIntegral.integral_of_le zero_le_one,integral_rpow (Or.inl h0),
      integral_rpow (Or.inl (by norm_num)),one_rpow,one_rpow,zero_rpow (by linarith),
      zero_rpow (by norm_num)]
    linarith [one_div_le_one_div_of_le (by norm_num : (0:ℝ)<15/8) hq]
  rw [integral_sub hi hj,hg] at hu
  change (∫ x in Ioi 0, f x) ≤ _
  linarith

theorem physical_upper (hp : 2 < p) (hd : delta p ≤ 1/16) (hs : 6 ≤ s) :
    F (delta p) (adj p) s ≤ (31/30)/(10*s) := by
  have hq : p < 3 := by unfold delta at hd;linarith
  have hs0 : 0 < s := by linarith
  have hi : IntegrableOn (fun x : ℝ => x^(3-p)*gauss x) (Ioi 0) := by
    have he : (fun x : ℝ => gauss x) = fun x => exp (-(1/2)*x^2) := by
      ext x; unfold gauss;ring_nf
    simp_rw [he]
    exact integrableOn_rpow_mul_exp_neg_mul_sq (by norm_num) (by linarith)
  have hh := (layers hp hq (show 1 ≤ s by linarith)).1
  obtain ⟨c,hc,_⟩ := reserve hp hq
  have hh' := hc.int s (by linarith)
  refine le_trans (b:=(∫ x in Ioi 0, phys p s x)) ?_ ?_
  · rw [← (layers hp hq (show 1 ≤ s by linarith)).2]
    apply integral_mono_ae hh' hh
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx' : 0 < x := hx
    have h1 := constant_pos hp hq
    have h2 := j_bound hc.hd (by linarith)
    apply mul_le_mul_of_nonneg_left _ (by unfold K; positivity)
    unfold adj charge
    have : 0 < J (delta p) := by linarith
    have h3 : 0 < p-2 := by linarith
    exact sub_le_self _ (by positivity)
  apply le_trans _ (div_le_div_of_nonneg_right (gaussian_integral hp hd)
    (show 0 ≤ 10*s by positivity))
  rw [← integral_div]
  apply integral_mono_ae (phys_int hp hq (by linarith)) (hi.integrable.div_const _)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx' : 0 < x := hx
  refine (mul_le_mul_of_nonneg_left (gaussian_barrier hs hx') (rpow_pos_of_pos hx' (-1-p)).le).trans_eq ?_
  have he : x^(3-p) = x^(-1-p)*x^4 := by
    rw [← rpow_natCast x 4,← rpow_add hx']; push_cast; ring_nf
  rw [he]; ring
end EK.SqrtChord

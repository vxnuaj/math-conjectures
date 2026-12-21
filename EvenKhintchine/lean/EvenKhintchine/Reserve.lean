import EvenKhintchine.Layers
noncomputable section
namespace EK.Minor
open Real MeasureTheory Set
variable {p s d : ℝ}

def J (d : ℝ) := ∫ x in Ioi (0:ℝ), exp (-x) * x^(-d)
private lemma j_int (hd : d < 1) :
    IntegrableOn (fun x => exp (-x) * x^(-d)) (Ioi 0) := by
  simpa only [show 1-d-1 = -d by ring] using
    GammaIntegral_convergent (show 0 < 1-d by linarith)

theorem j_bound (hd : 0 < d) (hd' : d < 1) : 9/25 ≤ J d := by
  let g := fun x : ℝ => exp (-x)*x^(-d)
  have hi := j_int hd'
  have h0 : 0 ≤ᵐ[volume.restrict (Ioi 0)] g := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    change 0 < x at hx
    change 0 ≤ g x
    unfold g;positivity
  apply le_trans _ (setIntegral_mono_set (s:=Ioc 0 1) hi h0
    (Filter.Eventually.of_forall Ioc_subset_Ioi_self))
  have hh : (∫ _x in Ioc (0:ℝ) 1, (9:ℝ)/25) = 9/25 := by
    rw [setIntegral_const,Real.volume_real_Ioc];norm_num
  rw [← hh]
  apply setIntegral_mono_on (integrableOn_const measure_Ioc_lt_top.ne)
    (hi.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc
  intro x hx
  have ha : (9:ℝ)/25 ≤ exp (-x) := by
    rw [exp_neg,le_inv_comm₀ (by norm_num) (exp_pos _)]
    linarith [exp_le_exp.mpr hx.2,exp_one_lt_d9]
  have hb : 1 ≤ x^(-d) := by
    simpa using rpow_le_rpow_of_nonpos hx.1 hx.2 (neg_nonpos.mpr hd.le)
  exact le_trans ha (le_mul_of_one_le_right (exp_pos _).le hb)

private theorem j_scale (hd : d < 1) (hs : 0 < s) :
    IntegrableOn (fun v => K d s v * v^(-d)) (Ioi 0) ∧
    (∫ v in Ioi 0, K d s v * v^(-d)) = J d/s := by
  let g := fun x : ℝ => exp (-x)*x^(-d)
  have he : (fun v => K d s v * v^(-d)) =ᵐ[volume.restrict (Ioi 0)] fun v => g (s*v) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    unfold g K
    rw [mul_rpow hs.le (show 0 ≤ v from le_of_lt hv),neg_mul];ring
  constructor
  · apply Integrable.congr _ he.symm
    apply (integrableOn_Ioi_comp_mul_left_iff g 0 hs).mpr
    simpa [g] using j_int hd
  · rw [integral_congr_ae he,integral_comp_mul_left_Ioi _ 0 hs,mul_zero,smul_eq_mul]
    change s⁻¹*J d = _
    ring

def charge (p : ℝ) := constant p * (p-2)/10000 / J (delta p)
def adj (p v : ℝ) := Q p v - charge p*v^(-delta p)

theorem shifted (hp : 2 < p) (hq : p < 3) (hv : 0 < v) :
    (2*v)^(-delta p)*B v ≤ adj p v := by
  have hd : 0 < delta p := by unfold delta;linarith
  have hd' : delta p < 1/2 := by unfold delta;linarith
  have hj := j_bound hd (by linarith)
  have hr : 2/3 ≤ (2:ℝ)^(-delta p) := by
    apply le_trans _ (rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (neg_le_neg hd'.le))
    rw [rpow_neg (by norm_num),← sqrt_eq_rpow,inv_eq_one_div,le_div_iff₀ (by positivity)]
    nlinarith [sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  have hh : charge p ≤ (2:ℝ)^(-delta p)/3600 := by
    unfold charge
    rw [div_le_iff₀ (by linarith : 0 < J (delta p))]
    linarith only [constant_bound hp hq,mul_le_mul hr hj (by norm_num) (by positivity)]
  have hq' := q_lower hp hv
  rw [mul_rpow (by norm_num) hv.le] at hq' ⊢
  unfold adj
  linarith only [hq',mul_le_mul_of_nonneg_right hh (rpow_nonneg hv.le (-delta p))]

theorem reserve (hp : 2 < p) (hq : p < 3) :
    ∃ c, Major (delta p) c (adj p) ∧ c ≤ ((6:ℝ)/5)^(-delta p) := by
  have hd : 0 < delta p := by unfold delta;linarith
  obtain ⟨c,hc,hc',h⟩ := sign_scale hd
  refine ⟨c,⟨hd,hc,?_,?_⟩,hc'⟩
  · intro v hv
    exact (h v hv).trans (shifted hp hq hv)
  · intro s hs
    have h1 := (layers hp hq (show 1 ≤ s by linarith)).1
    have h2 := (j_scale (show delta p < 1 by unfold delta;linarith) (show 0 < s by linarith)).1
    apply Integrable.congr (h1.integrable.sub (h2.integrable.const_mul (charge p)))
    exact Filter.Eventually.of_forall fun x => by simp only [Pi.sub_apply,adj]; ring

private theorem adj_eq (hp : 2 < p) (hq : p < 3) (hs : 1 ≤ s) :
    F (delta p) (adj p) s = (∫ x in Ioi 0, phys p s x) - constant p*((p-2)/10000)/s := by
  have hd : 0 < delta p := by unfold delta;linarith
  have hd' : delta p < 1 := by unfold delta;linarith
  have hj : 0 < J (delta p) := by linarith [j_bound hd hd']
  obtain ⟨hi,he⟩ := layers hp hq hs
  obtain ⟨hk,hf⟩ := j_scale hd' (show 0 < s by linarith)
  have hh (v) : K (delta p) s v * adj p v =
      K (delta p) s v * Q p v - charge p * (K (delta p) s v*v^(-delta p)) := by
    unfold adj;ring
  unfold F at *
  simp_rw [hh]
  rw [integral_sub hi (hk.integrable.const_mul _), integral_const_mul,he,hf]
  unfold charge
  congr 1; field_simp

theorem cost_eq (hp : 2 < p) (hq : p < 3) {n : ℕ} (hn : 1 ≤ n) (hs : 1 ≤ s) :
    constant p * cost n p (nu p) s = F (delta p) (adj p) s - F (delta p) (adj p) n := by
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have h := (normalize hp hq (gap_int (scale_law hp hq) hn hs)).2
  have hh (x) : wt p x * gap n s x = phys p s x - phys p n x := by unfold phys gap;ring
  simp_rw [hh] at h
  rw [integral_sub (phys_int hp hq hs) (phys_int hp hq hn')] at h
  rw [adj_eq hp hq hs,adj_eq hp hq hn',cost,mul_sub,← h,price]
  ring
end EK.Minor

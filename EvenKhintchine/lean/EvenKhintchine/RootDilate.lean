import EvenKhintchine.Scalar

noncomputable section
namespace EK.SqrtChord
open Real Set MeasureTheory Minor
variable {s d p a v : ℝ}

def scaled (p a v : ℝ) := a^(-delta p)*adj p (v/a)

theorem dilation (hp : 2 < p) (hq : p < 3) (ha : 1 ≤ a) (hs : 17/10 ≤ s) :
    IntegrableOn (fun v => K (delta p) s v * scaled p a v) (Ioi 0) ∧
    F (delta p) (scaled p a) s = a * F (delta p) (adj p) (a*s) := by
  have ha0 : 0 < a := by linarith
  have hs0 : 0 < s := by linarith
  obtain ⟨_,h,_⟩ := reserve hp hq
  let g := fun v => K (delta p) (a*s) v * adj p v
  have hi : IntegrableOn g (Ioi 0) := h.int _ (hs.trans (le_mul_of_one_le_left hs0.le ha))
  have he : (fun v => K (delta p) s v * scaled p a v) = fun v => g (a⁻¹*v) := by
    ext v
    unfold K scaled g
    rw [K,mul_rpow ha0.le hs0.le,show -(a*s)*(a⁻¹*v) = -s*v by field_simp,div_eq_inv_mul]
    ring
  have ha' := inv_pos.mpr ha0
  unfold F
  rw [he]
  constructor
  · apply (integrableOn_Ioi_comp_mul_left_iff g 0 ha').mpr
    simpa using hi
  rw [integral_comp_mul_left_Ioi _ 0 ha',mul_zero,inv_inv,smul_eq_mul]

theorem scaled_major (hp : 2 < p) (hq : p < 3) :
    ∃ c : ℝ, (2:ℝ)^(-delta p) ≤ c ∧ c ≤ ((6:ℝ)/5)^(-delta p) ∧
      ∀ a : ℝ, 1 ≤ a → Major (delta p) c (scaled p a) := by
  have hd : 0 < delta p := by unfold delta;linarith
  obtain ⟨c,hc,hu,hl⟩ := sign_scale hd
  refine ⟨c,?_,hu,fun a ha => ⟨hd,hc,?_,fun s hs => (dilation hp hq ha hs).1⟩⟩
  · have he : exp (-1) ≤ 1/2 := by
      rw [exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num)]
      linarith [add_one_le_exp 1]
    have hb : B 1 < 0 := by
      unfold B poly
      linarith [pow_le_pow_left₀ (exp_pos _).le he 15]
    have h1 := hl 1 (by norm_num)
    rw [mul_one] at h1
    exact le_of_mul_le_mul_right (by linarith only [h1]) (neg_pos.mpr hb)
  intro v hv
  have ha0 : 0 < a := by linarith
  have hv' := div_pos hv ha0
  have hb : B v ≤ B (v/a) := by
    have h1 := div_le_self hv.le ha
    unfold B poly
    gcongr
  refine (hl v hv).trans ((mul_le_mul_of_nonneg_left hb (by positivity)).trans ?_)
  apply le_trans _ (mul_le_mul_of_nonneg_left (shifted hp hq hv') (rpow_nonneg ha0.le _))
  rw [← mul_assoc,← mul_rpow ha0.le (by positivity),show a*(2*(v/a))=2*v by field_simp]

theorem scale_lower (hd : d ≤ 1/16) {c : ℝ} (hc : (2:ℝ)^(-d) ≤ c) :
    5/6 ≤ c*(6:ℝ)^(-d) := by
  apply le_trans _ (mul_le_mul_of_nonneg_right hc (by positivity))
  rw [← mul_rpow (by norm_num) (by norm_num),show (2:ℝ)*6=12 by norm_num]
  apply le_trans _ (rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 12) (neg_le_neg hd))
  rw [rpow_neg (by norm_num),le_inv_comm₀ (by norm_num) (by positivity)]
  apply le_of_pow_le_pow_left₀ (n:=16) (by norm_num) (by norm_num)
  rw [← rpow_mul_natCast (by norm_num)]
  norm_num

end EK.SqrtChord

import SmallCaps.InverseBudget

noncomputable section
namespace SmallCaps.QI
open Real Finset Filter Topology MeasureTheory
variable {n k j m : ℕ} {x y z t a b r h s u v B c : ℝ} {o : Bool} {A d e w : Vec n} {p : Fin n → ℤ}

open SmallCaps.Tilt

theorem normal_linear (hb : 0 < B) (u t : ℝ) :
    |t-u| * QI.normal B u t ≤ 21*fee B u t := by
  have hh := env_linear (by norm_num : (0:ℝ) < 2)
    (div_nonneg (abs_nonneg (t-u)) hb.le)
  rw [env,bump,div_pow,sq_abs] at hh
  unfold normal fee env bump
  rw [div_pow]
  have he := mul_le_mul_of_nonneg_left hh hb.le
  rw [← mul_assoc B, mul_div_cancel₀ _ hb.ne'] at he
  linarith only [he]

theorem fee_mem (hb : 0 < B) (u v r t : ℝ) :
    fee B u t ≤ fees B u v r t ∧ fee B v t ≤ fees B u v r t ∧ fee B r t ≤ fees B u v r t := by
  have h1 := fee_pos hb u t
  have h2 := fee_pos hb v t
  have h3 := fee_pos hb r t
  unfold fees
  exact ⟨by linarith,by linarith,by linarith⟩

theorem normal_out (hb : 0 < B) (ht : 1/4 ≤ |t|) :
    QI.normal B 0 t ≤ 84*fee B 0 t := by
  have he := normal_linear hb 0 t
  rw [sub_zero] at he
  linarith only [he,mul_le_mul_of_nonneg_right ht (normal_pos B 0 t).le]

theorem shifted_neg (d w : Vec n) (t : ℝ) : shifted d w (-t) = shifted d (-w) t := by
  unfold shifted
  apply prod_congr rfl
  intro i _
  rw [Pi.neg_apply,mul_neg,show - (d i*t) + w i = -(d i*t+ -w i) by ring,cos_neg]

theorem Row.far_pos (H : Row d B) (hw : normSq w ≤ 1) (ht : 1/2 ≤ t) (hu : t ≤ π) :
    |tent π t*shifted d w t| ≤ 4000000000*fee B π t := by
  have hp : 0 < t := by linarith
  have he := H.edge_weighted hw ht hu
  rw [show (π-t)/B = -((t-π)/B) by ring,show ∀ x, bump (-x) = bump x by simp [bump]] at he
  have hh : |tent π t| ≤ π-t := by
    rw [abs_of_nonneg (tent_pos pi_pos ⟨by linarith,hu⟩),tent,abs_of_pos hp,
      show 1-t/π = (π-t)/π by field_simp]
    exact div_le_self (sub_nonneg.mpr hu) (by linarith [pi_gt_three])
  rw [abs_mul,fee]
  linarith only [he,mul_le_mul_of_nonneg_right hh (abs_nonneg (shifted d w t))]

theorem Row.far (H : Row d B) (hw : normSq w ≤ 1) (ht : 1/2 ≤ |t|) (hu : |t| ≤ π) :
    |tent π t*shifted d w t| ≤ 4000000000*fees B 0 π (-π) t := by
  rcases le_total 0 t with h|h
  · rw [abs_of_nonneg h] at ht hu
    exact (H.far_pos hw ht hu).trans
      (mul_le_mul_of_nonneg_left (fee_mem H.pos 0 π (-π) t).2.1 (by norm_num))
  rw [abs_of_nonpos h] at ht hu
  have he := H.far_pos (w := -w) (by simpa [normSq] using hw) ht hu
  rw [tent_neg,shifted_neg,neg_neg,show fee B π (-t) = fee B (-π) t by
    unfold fee bump
    rw [div_pow,div_pow,show -t-π= -(t- -π) by ring,neg_sq]] at he
  exact he.trans (mul_le_mul_of_nonneg_left (fee_mem H.pos 0 π (-π) t).2.2 (by norm_num))


theorem Row.central_point (H : Row d B) (hb : 1/4 ≤ b)
    (ht : t ∈ Set.Icc (-b) b) (ht' : |t| ≤ 1/2) :
    QI.normal B 0 t ≤ tent b t * cubeCos d t + 3000000*fee B 0 t := by
  have hp : 0 < b := by linarith
  have he := normal_linear H.pos 0 t
  rw [sub_zero] at he
  have hf : |t| / b ≤ 4*|t| := by
    rw [div_le_iff₀ hp]
    linarith only [mul_le_mul_of_nonneg_right hb (abs_nonneg t)]
  have h1 : (1-tent b t)*QI.normal B 0 t ≤ 84*fee B 0 t := by
    rw [tent,sub_sub_cancel]
    linarith only [he,mul_le_mul_of_nonneg_right hf (normal_pos B 0 t).le]
  have h2 : QI.normal B 0 t - cubeCos d t ≤ 2000000*fee B 0 t := by
    rw [fee_zero,normal_zero]
    apply (abs_sub_le_iff.mp (H.normal ht')).2.trans
    linarith only [mul_le_mul_of_nonneg_right (mul_le_of_le_one_right H.pos.le H.one)
      (bump_pos (t/B)).le]
  have h3 := mul_le_mul_of_nonneg_left h2 (tent_pos hp ht)
  linarith only [h1,h3,mul_le_of_le_one_left (fee_pos H.pos 0 t).le (tent_le hp t),
    fee_pos H.pos 0 t]

theorem Row.central_average (H : Row d B) (hb : b = 1/4 ∨ b = π) :
    B*mass0 ≤ average d b 0 + 60000000000*B^2 := by
  have h1 : 1/4 ≤ b := by rcases hb with h|h <;> linarith [pi_gt_three]
  have h2 : 0 < b := by linarith
  simp only [average,zero_add]
  have hc : Continuous (fun t => tent b t*cubeCos d t) :=
    (tent_cont _).mul (cubeCos_cont d)
  have h3 : ∀ t, fee B 0 t ≤ fees B 0 π (-π) t := fun t => (fee_mem H.pos _ _ _ t).1
  have h4 : ∀ t, 0 < fees B 0 π (-π) t := fun t => fees_pos H.pos _ _ _ t
  have hw : ∀ t ∈ Set.Icc (-b) b, QI.normal B 0 t ≤
      tent b t*cubeCos d t + 5000000000*fees B 0 π (-π) t := by
    intro t ht
    rcases le_total |t| (1/2) with h|h
    · linarith only [H.central_point h1 ht h,h3 t,h4 t]
    have hu : |t| ≤ b := abs_le.mpr ht
    have he : b = π := hb.resolve_left (by linarith)
    subst b
    have hg := H.far (w := 0) (by simp [normSq]) h hu
    rw [shifted_zero] at hg
    linarith only [normal_out H.pos (by linarith : 1/4 ≤ |t|),h3 t,h4 t,(abs_le.mp hg).1]
  have ho : ∀ t, b ≤ |t| → QI.normal B 0 t ≤ 5000000000*fees B 0 π (-π) t := by
    intro t ht
    linarith only [normal_out H.pos (h1.trans ht),h3 t,h4 t]
  linarith only [budget_lower hc H.pos h2 (by norm_num : (0:ℝ) ≤ 5000000000) hw ho]

end SmallCaps.QI


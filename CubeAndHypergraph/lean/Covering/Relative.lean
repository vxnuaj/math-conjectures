import Covering.Precision

/-! A common relative-error bound for a wide range of sparse demands. -/
open Real
noncomputable section
namespace Cube
variable {r q d l t h b n : ℕ} [NeZero q]

lemma low_enough (hr : 64 ≤ r) (hq : 2 ≤ q) (hl : l ≤ d) (ht : 0 < t) (hb : h ≤ b)
    (ha : 4*r*t ≤ size q d l h)
    (hk : t ≤ d.choose l ∨ 8*(d-l+1)*r*t ≤ number q d l) :
    Enough q d l t h b ((1+6*err r)*frac q d l t) ((1+err r)*t) := by
  have he := err_pos hr
  have he' := err_low hr
  have hp : 0 < r := by omega
  have hN : (0:ℝ) < number q d l := Nat.cast_pos.mpr (number_pos hl)
  have hs : (0:ℝ) < r := Nat.cast_pos.mpr hp
  have hf : (0:ℝ) ≤ frac q d l t := frac_nn
  refine ⟨hq,hl,hb,lt_of_lt_of_le (by positivity) ha,by positivity,by positivity,
    err r/4,by positivity,?_,?_⟩
  · rcases hk with hx|hx
    · exact Or.inl hx
    right
    apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (show 1+6*err r ≤ 2 by linarith) hf) (Nat.cast_nonneg _))
    have hx' : 8*((d-l+1:ℕ):ℝ)*r*t ≤ number q d l := by exact_mod_cast hx
    unfold frac err
    field_simp; linarith
  apply enough_cost he.le he' (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hx : 4*(r:ℝ)*t ≤ size q d l h := by exact_mod_cast ha
  rw [err,div_mul_eq_mul_div,one_mul,le_div_iff₀ hs]
  linarith

lemma low_cost (hr : 64 ≤ r) (hd : 0 < d) (hl : l ≤ d) (ht : 2*r ≤ t) :
    (1 + (d:ℝ)/(↑(r*d:ℕ):ℝ)) *
      ((1+6*err r)*frac q d l t + 1/2^reserve q d + 1/2^reserve q d) ≤
        (1+9*err r)*frac q d l t := by
  have he := err_pos hr
  have he' := err_low hr
  have ep : (d:ℝ)/(↑(r*d:ℕ):ℝ) = err r := by
    have : (0:ℝ) < d := Nat.cast_pos.mpr hd
    rw [Nat.cast_mul,div_mul_eq_div_div_swap,div_self this.ne',err]
  rw [ep]
  have hN : (0:ℝ) < number q d l := Nat.cast_pos.mpr (number_pos hl)
  have he1 : (1:ℝ)/2^reserve q d ≤ 1/number q d l :=
    one_div_le_one_div_of_le hN (by exact_mod_cast number_le q d l)
  have hs : (1:ℝ)/number q d l + 1/number q d l ≤ err r*frac q d l t := by
    rw [frac,← add_div,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith [freq hr ht]) hN.le
  have hsum : (1+6*err r)*frac q d l t + 1/2^reserve q d + 1/2^reserve q d ≤
      (1+7*err r)*frac q d l t := by linarith
  apply (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 1+err r)).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (by nlinarith [mul_le_mul_of_nonneg_left he' he.le]) frac_nn

theorem sparse (hr : 64 ≤ r) (hq : 2 ≤ q) (hl : l < d)
    (ht : scale r q^9*d^2 ≤ t) (hu : t ≤ number q d l)
    (hb : h ≤ b) (ha : 4*r*t ≤ size q d l h)
    (hk : t ≤ d.choose l ∨ 8*(d-l+1)*r*t ≤ number q d l)
    (hw : ∀ j, weight q d h b j ≤ (scale r q:ℝ)^6)
    (hm : (1-err r)*number q d l ≤ tail q d l b) :
    affordable (Fin n) q d l t ((1+9*err r)*frac q d l t) := by
  have hd : 0 < d := by omega
  have htt := many_r hr hq hd ht
  have he := low_enough hr hq hl.le (by omega : 0 < t) hb ha hk
  have hr' : 0 < r := by omega
  have hB := scale_pos hr hq
  have hp := frac_nn (q := q) (d := d) (l := l) (t := t)
  have he' := err_pos hr
  by_cases ho : (1+6*err r)*frac q d l t ≤ 1
  · exact (repair _ he ho (by positivity) hw he'.le (Nat.mul_pos hr' hd)
      (scale_tail hr hq hd hl.le ht hm h)).mono le_rfl (low_cost hr hd hl.le htt)
  exact (full _ hu).mono le_rfl (by nlinarith [mul_nonneg he'.le hp])

theorem zero_anchor (hr : 64 ≤ r) (hq : 2 ≤ q) (hl : l < d)
    (ht : scale r q^9*d^2 ≤ t) (hu : t ≤ number q d l)
    (ha : 4*r*t ≤ d.choose l) :
    affordable (Fin n) q d l t ((1+9*err r)*frac q d l t) := by
  have he := err_pos hr
  have hB := scale_pos hr hq
  apply sparse hr hq hl ht hu (le_refl 0) (by rwa [size_zero])
    (Or.inl ((Nat.le_mul_of_pos_left _ (by omega : 0 < 4*r)).trans ha))
  · intro j
    rw [weight_one]
    exact one_le_pow₀ (by exact_mod_cast hB)
  rw [tail_zero]
  exact mul_le_of_le_one_left (Nat.cast_nonneg _) (by linarith)

end Cube

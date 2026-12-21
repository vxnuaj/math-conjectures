import SmallCaps.InverseTest

noncomputable section
namespace SmallCaps.QI
open Real Finset Filter Topology MeasureTheory
variable {n k j m : ℕ} {x y z t a b r h s u v B c : ℝ} {o : Bool} {A d e w : Vec n} {p : Fin n → ℤ}

/-! A global converse estimate, retaining the cusp at the even origin. -/
theorem gap_away (h : o = true ∨ 1/2 ≤ |y|) :
    gap o y ≤ 5*osc o y*bump y := by
  have he : 1+y^2 ≤ 5*denom o y := by
    rcases h with rfl|h
    · simp only [denom,if_true]
      linarith only [sq_abs y,abs_nonneg y,sq_nonneg y]
    unfold denom
    split <;> linarith only [h,sq_abs y,sq_nonneg y]
  rw [bump,mul_one_div,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right he (gap_nonneg o y),(contact o y).2]

theorem small_even (y : ℝ) : gap false y ≤ 8*|y| := by
  by_cases hy : y = 0
  · simp [hy,gap_zero,osc,sign]
  have h := (contact false y).2
  simp only [osc,sign,denom,Bool.false_eq_true,if_false,one_mul] at h
  have h₂ := one_sub_sq_div_two_le_cos (x := π*y)
  apply le_of_mul_le_mul_left _ (abs_pos.mpr hy)
  linarith only [h,h₂,mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ pi_pos.le pi_lt_four.le 2) (sq_nonneg y),sq_abs y,
    mul_nonneg (sq_nonneg |y|) (gap_nonneg false y)]

theorem small_weight (ht : |y| ≤ 1/2) : 1 ≤ 2*bump y := by
  rw [bump,mul_one_div,le_div_iff₀ (by positivity)]
  linarith only [pow_le_pow_left₀ (abs_nonneg y) ht 2,sq_abs y]

theorem gap_bound (o : Bool) (y : ℝ) : gap o y ≤ 10*bump y := by
  by_cases h : o = true ∨ 1/2 ≤ |y|
  · linarith only [gap_away h,mul_le_mul_of_nonneg_right (osc_bound o y).2 (bump_pos y).le]
  push Not at h
  rw [Bool.eq_false_iff.mpr h.1]
  linarith only [small_even y,h.2,small_weight h.2.le]

theorem small_grid (ha : 1/2 ≤ a) (hu : a ≤ 3/2) (hy : |y| ≤ 1/2) (l : ℤ) :
    |y| ≤ 2*|a*y-l| := by
  have hp : 0 < a := by linarith
  by_cases hl : l = 0
  · rw [hl,Int.cast_zero,sub_zero,abs_mul,abs_of_pos hp]
    linarith only [mul_le_mul_of_nonneg_right ha (abs_nonneg y)]
  have he : 1 ≤ |(l:ℝ)| := by
    have hi : 1 ≤ |l| := by have := abs_pos.mpr hl; omega
    exact_mod_cast hi
  have h := abs_sub_abs_le_abs_sub (l:ℝ) (a*y)
  rw [abs_sub_comm,abs_mul,abs_of_pos hp] at h
  linarith only [h,he,hy,mul_le_mul hu hy (abs_nonneg y) (by norm_num)]

theorem osc_grid {l : ℤ} (hl : (-1:ℝ)^l = sign o)
    (hc : |a-1| ≤ c) (y : ℝ) :
    osc o y ≤ 16*((c*y)^2+(a*y-l)^2) := by
  have h0 : 0 ≤ c := (abs_nonneg _).trans hc
  have h := one_sub_sq_div_two_le_cos (x := π*y-(l:ℝ)*π)
  rw [cos_sub_int_mul_pi,hl,show π*y-(l:ℝ)*π = π*(y-l) by ring] at h
  have h₂ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hc 2) (sq_nonneg y)
  rw [sq_abs] at h₂
  unfold osc
  linarith only [h,h₂,mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ pi_pos.le pi_lt_four.le 2) (sq_nonneg (y-l)),
    sq_nonneg ((a-1)*y + (a*y-l))]


theorem bump_eq (x : ℝ) : bump x + x^2*bump x = 1 := by
  unfold bump
  field_simp

theorem osc_weight {l : ℤ} (hl : (-1:ℝ)^l = sign o) (hc : |a-1| ≤ c) (y : ℝ) :
    osc o y*bump y ≤ 18*c^2*bump (c*y) + 16*(a*y-l)^2*bump y := by
  have hp := (bump_pos (c*y)).le
  have h₁ := mul_le_mul_of_nonneg_right (osc_grid hl hc y) hp
  have h₂ := mul_le_mul_of_nonneg_right (osc_bound o y).2 (mul_nonneg (sq_nonneg (c*y)) hp)
  have h₃ := mul_le_mul_of_nonneg_left (bump_eq (c*y)).le (sq_nonneg (a*y-l))
  have h₄ : osc o y ≤ 18*(c*y)^2*bump (c*y) + 16*(a*y-l)^2 := by
    linarith only [h₁,h₂,h₃,congrArg (osc o y*·) (bump_eq (c*y)),
      mul_nonneg (sq_nonneg (a*y-l)) (mul_nonneg (sq_nonneg (c*y)) hp)]
  linarith only [mul_le_mul_of_nonneg_right h₄ (bump_pos y).le,
    congrArg (c^2*bump (c*y)*·) (bump_eq y),
    mul_nonneg (mul_nonneg (sq_nonneg c) hp) (bump_pos y).le]

def power (o : Bool) (s : ℝ) := if o then s^2 else s

theorem total_point {l : ℤ} (hl : (-1:ℝ)^l = sign o) (hc : |a-1| ≤ c)
    (hu : c ≤ 1/2) (hs : 0 ≤ s) (hs' : s ≤ 1) (he : a*y-l = s*v) :
    gap o y ≤ 90*c^2*bump (c*y)+80*power o s*((1+v^2)*bump y) := by
  have h0 := (bump_pos y).le
  have h1 := mul_nonneg (sq_nonneg c) (bump_pos (c*y)).le
  by_cases h : o = true ∨ 1/2 ≤ |y|
  · have h2 := osc_weight hl hc y
    rw [he,mul_pow] at h2
    have h3 : s^2 ≤ power o s := by
      unfold power
      split
      · exact le_rfl
      exact pow_le_of_le_one hs hs' (by decide)
    have h4 := mul_le_mul_of_nonneg_right h3 (mul_nonneg (add_nonneg zero_le_one (sq_nonneg v)) h0)
    linarith only [gap_away h,h2,h4,mul_nonneg (sq_nonneg s) h0]
  push Not at h
  have hb := abs_le.mp hc
  have hh := small_grid (by linarith only [hu,hb.1] : 1/2 ≤ a)
    (by linarith only [hu,hb.2] : a ≤ 3/2) h.2.le l
  rw [he,abs_mul,abs_of_nonneg hs] at hh
  have hv : |v| ≤ 1+v^2 := by linarith only [sq_nonneg (|v|-1),sq_abs v,sq_nonneg v]
  have hv' := mul_le_mul_of_nonneg_left hv hs
  rw [Bool.eq_false_iff.mpr h.1,power,if_neg (by decide)]
  linarith only [small_even y,hh,hv',h1,
    mul_le_mul_of_nonneg_left (small_weight h.2.le) (show 0 ≤ s*(1+v^2) by positivity),
    show 0 ≤ s*(1+v^2) by positivity]

end SmallCaps.QI


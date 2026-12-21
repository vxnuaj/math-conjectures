import SmallCaps.OddEuler

noncomputable section
namespace SmallCaps.OddLaw
open SmallCaps.Switch Real Finset Filter Topology MeasureTheory
variable {m n k j l : ℕ} {x y z t a b r h s v : ℝ}

theorem light_hermite (ha : 0 < a) (hl : a ≤ 1) :
    3*part 0 a - 12*a*part 1 a + 4*a^2*part 2 a < 0 := by
  let s := √(a/π)
  have hs : 0 < s := by unfold s; positivity
  have he : s^2 = a/π := sq_sqrt (by positivity)
  have hh : 1 ≤ dc s := by
    unfold dc
    rw [he]
    field_simp
    nlinarith [pi_gt_d2]
  have hx : prec s = a := by rw [prec,he]; field_simp
  simpa only [hx] using hermite hs hh

theorem light_kurtosis (ha : 0 < a) (hl : a ≤ 1) :
    part 0 a * part 2 a < 3*(part 1 a)^2 := by
  have hh := mul_neg_of_pos_of_neg (part_pos 0 ha) (light_hermite ha hl)
  apply lt_of_mul_lt_mul_left _ (sq_nonneg a)
  linarith only [hh,sq_nonneg (part 0 a-2*a*part 1 a)]

theorem heavy_ratio (ha : 1 ≤ a) (j : ℕ) :
    term 2 a (oddIdx (j+1)) ≤ 81*exp (-(8*a))*term 2 a (oddIdx j) := by
  have h1 : (oddIdx (j+1):ℝ) ≤ 3*(oddIdx j:ℝ) := by
    exact_mod_cast (by unfold oddIdx; omega : oddIdx (j+1) ≤ 3*oddIdx j)
  have h2 : 8 ≤ (oddIdx (j+1):ℝ)^2 - (oddIdx j:ℝ)^2 := by
    unfold oddIdx
    push_cast
    linarith [Nat.cast_nonneg j (α := ℝ)]
  have h3 : exp (-a*(oddIdx (j+1):ℝ)^2) ≤ exp (-(8*a))*exp (-a*(oddIdx j:ℝ)^2) := by
    rw [← exp_add]
    exact exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ a)])
  have he := mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) h1 4) h3 (exp_pos _).le
    (by positivity)
  unfold term
  linarith only [he]

theorem heavy_sum (ha : 1 ≤ a) :
    part 2 a ≤ exp (-a)+81*exp (-(8*a))*part 2 a := by
  have h := terms odd_inj 2 (show 0 < a by linarith)
  have he := ((summable_nat_add_iff 1).mpr h).tsum_le_tsum
    (heavy_ratio ha) (h.mul_left _)
  rw [tsum_mul_left] at he
  have hh := h.tsum_eq_zero_add
  have hf : term 2 a (oddIdx 0) = exp (-a) := by simp [term,oddIdx]
  rw [hf] at hh
  unfold part seriesAt
  linarith only [hh,he]

theorem heavy_factor (ha : 1 ≤ a) : 81*exp (-(8*a)) ≤ 1/2 := by
  rw [exp_neg,← div_eq_mul_inv,div_le_div_iff₀ (exp_pos _) (by norm_num)]
  linarith only [exp_linear_eight (show 8 ≤ 8*a by linarith),ha]

theorem heavy_mass (ha : 0 < a) : exp (-a) ≤ part 0 a := by
  have he := (terms odd_inj 0 ha).le_tsum 0 (fun _ _ => term_nonneg _ _ _)
  simpa [part,seriesAt,term,oddIdx] using he

theorem heavy_bound (ha : 1 ≤ a) : part 2 a ≤ 2*exp (-a) := by
  have hp := part_pos 2 (show 0 < a by linarith)
  linarith only [heavy_sum ha,mul_le_mul_of_nonneg_right (heavy_factor ha) hp.le]

theorem kurtosis (ha : 0 < a) : part 0 a * part 2 a < 3*(part 1 a)^2 := by
  rcases le_total a 1 with h|h
  · exact light_kurtosis ha h
  have he := part_ge ha
  have hp := part_pos 1 ha
  have hm : part 2 a ≤ 2*part 1 a := by linarith only [heavy_bound h,heavy_mass ha,he]
  linarith only [sq_pos_of_pos hp,mul_le_mul he hm (part_pos 2 ha).le hp.le]

end SmallCaps.OddLaw


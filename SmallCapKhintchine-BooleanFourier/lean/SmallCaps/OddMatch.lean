import SmallCaps.OddKurtosis

noncomputable section
namespace SmallCaps.OddLaw
open SmallCaps.Switch Real Finset Filter Topology MeasureTheory
variable {m n k j l : ℕ} {x y z t a b r h s v : ℝ}

theorem part_high (ha : 0 < a) : part 1 a ≤ part 2 a := by
  apply (terms odd_inj 1 ha).tsum_le_tsum _ (terms odd_inj 2 ha)
  intro j
  unfold term
  have h : 1 ≤ (oddIdx j:ℝ) := by exact_mod_cast (by unfold oddIdx; omega : 1 ≤ oddIdx j)
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (one_le_pow₀ h) (by decide))
    (exp_pos _).le

theorem above (hv : 1 < v) :
    v*part 0 (1/(4*v)) < part 1 (1/(4*v)) := by
  have hp : 0 < v := by linarith
  have ha : 0 < 1/(4*v) := by positivity
  have hl : 1/(4*v) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have he := light_hermite ha hl
  have hh := mul_nonneg (sq_nonneg (1/(4*v))) (part_pos 2 ha).le
  have hf : 3*part 0 (1/(4*v)) < 12*(1/(4*v))*part 1 (1/(4*v)) := by
    linarith only [he,hh]
  rw [show 12*(1/(4*v))=3/v by field_simp; ring,div_mul_eq_mul_div,lt_div_iff₀ hp] at hf
  linarith only [hf]

theorem below (hv : 1 < v) (ha : 1 ≤ a) (hh : 162 ≤ (v-1)*(8*a+1)) :
    part 1 a ≤ v*part 0 a := by
  have hp : 0 < a := by linarith
  have h : 162*exp (-(8*a)) ≤ v-1 := by
    rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
    exact hh.trans (mul_le_mul_of_nonneg_left (add_one_le_exp _) (by linarith))
  have hs : part 1 a ≤ exp (-a)+162*exp (-(8*a))*exp (-a) := by
    linarith only [heavy_sum ha,part_high hp,mul_le_mul_of_nonneg_left (heavy_bound ha)
      (exp_pos (-(8*a))).le]
  linarith only [hs,mul_le_mul_of_nonneg_right h (exp_pos (-a)).le,
    mul_le_mul_of_nonneg_left (heavy_mass hp) (by linarith : 0 ≤ v)]

theorem match_var (hv : 1 < v) : ∃ a, 0 < a ∧ part 1 a = v*part 0 a := by
  let lo := 1/(4*v)
  let hi := 1+162/(v-1)
  have hp : 0 < v := by linarith
  have hl : 0 < lo := by unfold lo; positivity
  have h1 : lo ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hh : 1 ≤ hi := le_add_of_nonneg_right (div_nonneg (by norm_num) (by linarith))
  have h2 : 162 ≤ (v-1)*(8*hi+1) := by
    have h3 := mul_div_cancel₀ (162:ℝ) (by linarith : (v-1:ℝ) ≠ 0)
    unfold hi
    linarith only [hv,h3]
  let g := fun a => part 1 a - v*part 0 a
  have hc : ContinuousOn g (Set.Icc lo hi) := by
    intro a h
    have ha := hl.trans_le h.1
    exact ((series_deriv odd_inj 1 ha).continuousAt.sub
      ((series_deriv odd_inj 0 ha).continuousAt.const_mul v)).continuousWithinAt
  obtain ⟨a,ha,h0⟩ := intermediate_value_Icc' (h1.trans hh) hc
    (show (0:ℝ) ∈ Set.Icc (g hi) (g lo) from
      ⟨sub_nonpos.mpr (below hv hh h2),sub_nonneg.mpr (above hv).le⟩)
  exact ⟨a,hl.trans_le ha.1,sub_eq_zero.mp h0⟩

end SmallCaps.OddLaw


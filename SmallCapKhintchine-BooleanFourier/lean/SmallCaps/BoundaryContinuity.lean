import SmallCaps.BoundaryFinite
import SmallCaps.BoundaryOscillation

/-! Moduli of continuity, normalization at the origin and the flat prices. -/
noncomputable section
namespace SmallCaps.Grid
open Real Finset
variable {n : ℕ} {β : Fin n → ℕ} {w : Vec n} {x d : ℝ}

theorem even_floor_value (h : ℝ) : 16 ≤ boundary false h := by
  obtain ⟨_,_,w,hp,_,he⟩ := boundary_attained false h
  rw [← he,tariff,if_neg (by decide : false ≠ true)]
  have hm := moment_positive w
  exact le_add_of_le_of_nonneg (by linarith only [hp.gap]) (by positivity)

theorem boundary_lip_odd (a b : ℝ) :
    |boundary true a-boundary true b| ≤ |a^2-b^2|/8 := by
  have ht (x y : ℝ) : boundary true x - boundary true y ≤ |x^2-y^2|/8 := by
    obtain ⟨m,γ,v,hp,_,he⟩ := boundary_attained true y
    apply (sub_le_sub (hp.upper true x) he.le).trans
    have hh := pow_le_pow_left₀ zero_le_one hp.force 2
    rw [sq_abs,one_pow] at hh
    simp only [tariff,if_true,add_sub_add_left_eq_sub,← sub_div]
    exact (div_le_div_of_nonneg_right (le_abs_self _) (by positivity)).trans
      (div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) (by linarith only [hh]))
  rw [abs_le]
  exact ⟨by rw [neg_le,neg_sub,abs_sub_comm (a^2)]; exact ht b a,ht a b⟩

theorem boundary_lip_even (a b : ℝ) :
    |boundary false a-boundary false b| ≤ |a-b| := by
  have ht (x y : ℝ) : boundary false x - boundary false y ≤ |x-y| := by
    obtain ⟨m,γ,v,hp,_,he⟩ := boundary_attained false y
    apply (sub_le_sub (hp.upper false x) he.le).trans
    have hg : |H γ^2-x|-|H γ^2-y| ≤ |x-y| := by
      have hm := abs_sub_abs_le_abs_sub (H γ^2-x) (H γ^2-y)
      rwa [show H γ^2-x-(H γ^2-y)= -(x-y) by ring,abs_neg] at hm
    simp only [tariff,Bool.false_eq_true,if_false,add_sub_add_left_eq_sub,← sub_div,← sub_mul]
    rw [div_le_iff₀ (zero_lt_one.trans_le hp.force)]
    exact (mul_le_mul_of_nonneg_right hg (moment_positive _)).trans
      (mul_le_mul_of_nonneg_left ((moment_hi hp.unit.le).trans hp.force) (abs_nonneg _))
  rw [abs_le]
  exact ⟨by rw [neg_le,neg_sub,abs_sub_comm a]; exact ht b a,ht a b⟩

def centerCost (o : Bool) : ℝ := if o then 8 else 40

theorem centerCost_pos (o : Bool) : 0 < centerCost o := by cases o <;> norm_num [centerCost]

theorem boundary_center (o : Bool) : boundary o 0 = centerCost o := by
  cases o
  · rw [(boundary_even_iff 0).mpr (by norm_num)]
    norm_num [centerCost]
  rw [(boundary_odd_iff 0).mpr (by norm_num)]
  norm_num [centerCost]

def offsetCost (d : ℝ) := max d (-d/2)

theorem offsetCost_nn (d : ℝ) : 0 ≤ offsetCost d := by
  rcases le_total 0 d with hd|hd
  · exact le_max_of_le_left hd
  exact le_max_of_le_right (by linarith only [hd])

theorem step_offset (d : ℝ) : stepSq d = offsetCost d / 2 := by
  unfold offsetCost stepSq
  rcases le_total 0 d with hd|hd
  · rw [max_eq_left (by linarith only [hd] : d/2 ≥ -d/4),
      max_eq_left (by linarith only [hd] : d ≥ -d/2)]
  rw [max_eq_right (by linarith only [hd] : d/2 ≤ -d/4),
    max_eq_right (by linarith only [hd] : d ≤ -d/2)]
  ring

theorem tied_prices (x d : ℝ) :
    tiedCost true x d = x*offsetCost d ∧ tiedCost false x d = 2*x*√(offsetCost d) := by
  simp only [tiedCost,if_true,Bool.false_eq_true,if_false,step_offset,sqrt_div (offsetCost_nn d)]
  refine ⟨by ring,?_⟩
  field_simp
  linarith only [congrArg (fun z => x*√(offsetCost d)*z) (sq_sqrt (by norm_num : (0:ℝ) ≤ 2))]

theorem odd_inner_cross (hx : 0 < x) :
    tiedCost true x d = 8 ↔ d = 8/x ∨ d = -16/x := by
  rw [(tied_prices x d).1,eq_div_iff hx.ne',eq_div_iff hx.ne',offsetCost]
  rcases le_total 0 d with hd|hd
  · rw [max_eq_left (by linarith only [hd])]
    have hz := mul_nonneg hd hx.le
    constructor
    · intro h; exact Or.inl (by linarith only [h])
    rintro (h|h) <;> linarith only [h,hz]
  rw [max_eq_right (by linarith only [hd])]
  have hz := mul_nonpos_of_nonpos_of_nonneg hd hx.le
  constructor
  · intro h; exact Or.inr (by linarith only [h])
  rintro (h|h) <;> linarith only [h,hz]

theorem even_inner_cross (hx : 0 < x) :
    tiedCost false x d = 40 ↔ d = 400/x^2 ∨ d = -800/x^2 := by
  rw [(tied_prices x d).2,eq_div_iff (by positivity),eq_div_iff (by positivity),
    ← sq_eq_sq₀ (by positivity) (by positivity),mul_pow,sq_sqrt (offsetCost_nn d),offsetCost]
  rcases le_total 0 d with hd|hd
  · rw [max_eq_left (by linarith only [hd])]
    have hz := mul_nonneg hd (sq_nonneg x)
    constructor
    · intro h; exact Or.inl (by linarith only [h])
    rintro (h|h) <;> linarith only [h,hz]
  rw [max_eq_right (by linarith only [hd])]
  have hz := mul_nonpos_of_nonpos_of_nonneg hd (sq_nonneg x)
  constructor
  · intro h; exact Or.inr (by linarith only [h])
  rintro (h|h) <;> linarith only [h,hz]

end SmallCaps.Grid

import SmallCaps.InverseBias

noncomputable section
namespace SmallCaps.QI
open Real Finset Filter Topology MeasureTheory
variable {n k j m : ℕ} {x y z t a b r h s u v B c : ℝ} {o : Bool} {d e w : Vec n}

def denom (o : Bool) (x : ℝ) := if o then (1+|x|)^2 else |x| *(1+|x|)

theorem denom_nonneg (o : Bool) (x : ℝ) : 0 ≤ denom o x := by
  unfold denom
  split <;> positivity

theorem denom_le (o : Bool) (x : ℝ) : denom o x ≤ (1+|x|)^2 := by
  unfold denom
  split
  · exact le_rfl
  nlinarith [abs_nonneg x]

theorem gap_zero (o : Bool) : gap o 0 = 2/π^2*osc o 0 := by
  cases o <;> simp [gap,profile,osc,sign]

theorem gap_pos_formula (o : Bool) (hx : 0 < x) :
    gap o x = 2/π^2*x*bias o x := by
  rw [gap,profile,abs_of_pos hx,bias]
  field_simp
  ring

theorem gap_nonneg (o : Bool) (x : ℝ) : 0 ≤ gap o x := by
  suffices ∀ y, 0 ≤ y → 0 ≤ gap o y by
    rcases le_total 0 x with h|h
    · exact this x h
    simpa only [gap_neg] using this (-x) (neg_nonneg.mpr h)
  intro y hy
  rcases hy.eq_or_lt with rfl|hp
  · rw [gap_zero]
    exact mul_nonneg (by positivity) (osc_bound _ _).1
  have hq : 0 ≤ pot o y := by unfold pot; split <;> positivity
  have hb : 0 ≤ bias o y := by
    linarith only [(bias_bound o hp).1,mul_nonneg (osc_bound o y).1 hq]
  rw [gap_pos_formula o hp]
  positivity

theorem contact (o : Bool) (x : ℝ) :
    osc o x ≤ 15*denom o x*gap o x ∧ denom o x*gap o x ≤ osc o x := by
  suffices ∀ y, 0 ≤ y → osc o y ≤ 15*denom o y*gap o y ∧
      denom o y*gap o y ≤ osc o y by
    rcases le_total 0 x with h|h
    · exact this x h
    simpa only [gap_neg,osc_neg,denom,abs_neg] using this (-x) (neg_nonneg.mpr h)
  intro y hy
  have hπ : 2 ≤ π^2 ∧ π^2 ≤ 10 := by constructor <;> nlinarith [pi_gt_three,pi_lt_d2]
  have h1 : osc o y ≤ 3*π^2/2*(denom o y*gap o y) ∧
      π^2/2*(denom o y*gap o y) ≤ osc o y := by
    rcases hy.eq_or_lt with rfl|hp
    · rw [gap_zero]
      cases o <;> norm_num [osc,sign,denom]
      field_simp
      norm_num
    have he : denom o y*y*pot o y = 1 := by
      unfold pot denom
      rw [abs_of_pos hp,add_comm (1:ℝ) y]
      split <;> field_simp
    have hd : 0 ≤ denom o y*y := mul_nonneg (denom_nonneg _ _) hp.le
    obtain ⟨hl,hu⟩ := bias_bound o hp
    rw [gap_pos_formula o hp]
    have hr : π^2/2*(denom o y*(2/π^2*y*bias o y)) = denom o y*y*bias o y := by
      field_simp
    have hg := congrArg (osc o y * ·) he
    constructor
    · linarith only [hr,hg,mul_le_mul_of_nonneg_left hl hd]
    linarith only [hr,hg,mul_le_mul_of_nonneg_left hu hd]
  have hg := mul_nonneg (denom_nonneg o y) (gap_nonneg o y)
  constructor
  · linarith only [h1.1,mul_le_mul_of_nonneg_right hπ.2 hg]
  linarith only [h1.2,mul_le_mul_of_nonneg_right hπ.1 hg]

theorem gap_test (o : Bool) (x : ℝ) : osc o x ≤ 15*(1+|x|)^2*gap o x :=
  (contact o x).1.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (denom_le o x) (by norm_num)) (gap_nonneg _ _))

end SmallCaps.QI


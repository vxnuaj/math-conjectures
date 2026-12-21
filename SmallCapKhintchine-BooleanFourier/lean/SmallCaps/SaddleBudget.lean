import SmallCaps.SaddleScalar

noncomputable section
namespace SmallCaps.Tilt
open Real Finset MeasureTheory
variable {n : ℕ} {a : Vec n} {t v x b r z : ℝ}

/-! Exact polynomial bounds for the compensated one-coordinate integral.
The two polynomials are nonnegative in the basis 1-y, y-y², …, y¹⁰
on the rescaled unit interval. All coefficients are checked by Lean. -/

def amount (z : ℝ) := (1+61/100*z)*(1+3/5*z)*(1+2/23*z*(1+3/5*z)^2)
def taylorFive (x : ℝ) := 1+x+x^2/2+x^3/6+x^4/24+x^5/120

theorem taylorFive_le (hx : 0 ≤ x) : taylorFive x ≤ exp x := by
  apply le_trans _ (Real.sum_le_exp_of_nonneg hx 6)
  norm_num [taylorFive,Finset.sum_range_succ,Nat.factorial]

def credit (z m : ℝ) :=
  let d := 60+16*z
  let y := 115*z
  (19/20-11/50*m)*(d^5+y*d^4+y^2*d^3/2+y^3*d^2/6+y^4*d/24+y^5/120) -
    (amount z-1/20)*d^5

set_option maxHeartbeats 900000 in
theorem credit_polynomials (hx : 0 ≤ x) (hx' : x ≤ 1) :
    0 ≤ credit x x ∧ 0 ≤ credit (1+2/3*x) 1 := by
  have hp (i : ℕ) : x^(i+1) ≤ x^i := by
    rw [pow_succ]
    exact mul_le_of_le_one_right (pow_nonneg hx _) hx'
  have hz : 0 ≤ x^10 := by positivity
  simp only [credit,amount]
  ring_nf
  have h0 := hp 0
  have h1 := hp 1
  have h2 := hp 2
  have h3 := hp 3
  have h4 := hp 4
  have h5 := hp 5
  have h6 := hp 6
  have h7 := hp 7
  have h8 := hp 8
  have h9 := hp 9
  norm_num at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  constructor <;> linarith

theorem credit_nonneg (hz : 0 ≤ z) (hu : z ≤ 5/3) : 0 ≤ credit z (min z 1) := by
  rcases le_total z 1 with h|h
  · rw [min_eq_left h]
    exact (credit_polynomials hz h).1
  rw [min_eq_right h]
  have hp := (credit_polynomials (x := 3/2*(z-1)) (by linarith) (by linarith)).2
  rwa [show 1+2/3*(3/2*(z-1)) = z by ring] at hp

def quote (z : ℝ) := 115*z/(60+16*z)

theorem credit_budget (hz : 0 ≤ z) (hu : z ≤ 5/3) :
    amount z - 1/20 ≤ (19/20-11/50*min z 1)*exp (quote z) := by
  have hd : 0 < 60+16*z := by positivity
  have hh : 0 < 19/20-11/50*min z 1 := by linarith only [min_le_right z (1:ℝ)]
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (taylorFive_le (show 0 ≤ quote z by unfold quote; positivity)) hh.le)
  have h := credit_nonneg hz hu
  apply le_of_mul_le_mul_right _ (pow_pos hd 5)
  have he : taylorFive (quote z)*(60+16*z)^5 =
      (60+16*z)^5+(115*z)*(60+16*z)^4+(115*z)^2*(60+16*z)^3/2+
      (115*z)^3*(60+16*z)^2/6+(115*z)^4*(60+16*z)/24+(115*z)^5/120 := by
    unfold taylorFive quote
    field_simp
  rw [mul_assoc (19/20-11/50*min z 1),he]
  exact sub_nonneg.mp h

theorem floor_sq (ht : 24/5 ≤ t) : 23 ≤ t^2 := by nlinarith only [ht]

def debt (t b : ℝ) := loss (t*b)/b^2

theorem debt_lower (hb : 0 < b) (t : ℝ) :
    t^2*(t*b)^2 / denom (t*b) ≤ debt t b := by
  apply le_trans _ (div_le_div_of_nonneg_right (loss_rational (t*b)) (sq_nonneg b))
  have h := denom_pos (t*b)
  exact le_of_eq (by field_simp)

theorem quote_le (ht : 24/5 ≤ t) (hb : 0 < b) : quote ((t*b)^2) ≤ debt t b := by
  apply le_trans _ (debt_lower hb t)
  have he : quote ((t*b)^2) = 23*(t*b)^2 / denom (t*b) := by
    unfold quote denom
    field_simp
    ring
  rw [he]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (floor_sq ht) (sq_nonneg _))
    (denom_pos _).le

theorem debt_nonneg (t b : ℝ) : 0 ≤ debt t b := by
  have h := div_nonneg (sq_nonneg ((t*b)^2)) (denom_pos (t*b)).le
  rw [← pow_mul] at h
  exact div_nonneg (h.trans (loss_rational _)) (sq_nonneg b)

theorem high_debt (ht : 24/5 ≤ t) (hb : 0 < b) (hz : 5/3 ≤ (t*b)^2) :
    63/50*t ≤ (19/20-11/50)*exp (debt t b) := by
  have h₁ : t^2*(5/52) ≤ debt t b := by
    apply le_trans _ (debt_lower hb t)
    rw [le_div_iff₀ (denom_pos _),mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg t)
    unfold denom
    linarith only [hz]
  have h₂ : 17/2 ≤ exp (23*5/52) :=
    le_trans (by norm_num [taylorFive]) (taylorFive_le (by norm_num))
  have h₃ : t/(24/5) ≤ exp (t^2*(5/52)-23*5/52) := by
    apply le_trans _ (Real.add_one_le_exp _)
    nlinarith only [ht,sq_nonneg (t-24/5)]
  have h₄ := mul_le_mul h₂ h₃ (by linarith only [ht]) (exp_pos _).le
  rw [← exp_add,add_sub_cancel] at h₄
  linarith only [h₄,exp_le_exp.mpr h₁,ht]

end SmallCaps.Tilt

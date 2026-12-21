import Covering.RareWidth
import Covering.IdleSparse

/-! Explicit parameters for both samples and for the final repair. -/
noncomputable section
namespace Cube.Rare
variable {q d b l t r : ℕ}

def pShort (r q d l b t : ℕ) : ℝ := (1+4*err r)*cost r q d b t/number q d l
def pLong (r q d l b t : ℕ) : ℝ :=
  (1+err r)*(d+1)*(r:ℝ)*(factor q d:ℝ)^2*cost r q d b t/number q d l

lemma cost_nonneg (r q d b t : ℕ) : 0 ≤ cost r q d b t := by unfold cost; positivity
lemma row_pos (hd : 16*r ≤ d) (hr : 64 ≤ r) (hl : l ≤ 1) (hq : 2 ≤ q) :
    (0:ℝ) < number q d l := by
  haveI : NeZero q := ⟨by omega⟩
  exact Nat.cast_pos.mpr (number_pos (by omega))

lemma can_short (hr : 64 ≤ r) (hd : 16*r ≤ d) (hq : 2 ≤ q) (hl : l ≤ 1)
    (ht : t ≤ d^3) (b : ℕ) :
    funded q d (spanLen r b) (shortDim b l (extra q d)) (tailBits q d) t
      (goal r q d l) (err r) (pShort r q d l b t) := by
  have he := err_pos hr
  have h := cost_nonneg r q d b t
  have hn := row_pos hd hr hl hq
  refine ⟨by unfold pShort; positivity,he,(meets_thresholds hr hd hq hl ht).2,?_⟩
  have hw := pay hr (le_refl 1) ((width_small hr hl q d b).trans_eq (mul_one _).symm) t
  rw [Nat.cast_one,mul_one] at hw
  apply hw.trans
  have ha : 1+err r ≤ (1+4*err r)*(1-2*err r) := by nlinarith [err_low hr]
  apply (mul_le_mul_of_nonneg_right ha h).trans_eq
  unfold pShort goal
  field_simp

lemma can_long (hr : 64 ≤ r) (hd : 16*r ≤ d) (hq : 2 ≤ q) (hl : l ≤ 1)
    (ht : t ≤ d^3) (b : ℕ) :
    funded q d (spanLen r b) (shortDim b l (extra q d) + (d+tailBits q d)) (tailBits q d) t
      (fallback r q d l) (err r) (pLong r q d l b t) := by
  have he := err_pos hr
  have h := cost_nonneg r q d b t
  have hn := row_pos hd hr hl hq
  refine ⟨by unfold pLong; positivity,he,(meets_thresholds hr hd hq hl ht).1,?_⟩
  apply (pay hr (by omega) (width_big hr hl q d b) t).trans_eq
  have hf : (0:ℝ) < factor q d := Nat.cast_pos.mpr (change_pos ..)
  have hr' : (0:ℝ) < r := Nat.cast_pos.mpr (by omega)
  unfold pLong fallback err
  push_cast
  field_simp

lemma long_cost (hr : 64 ≤ r) (hd : 16*r ≤ d) (hq : 2 ≤ q) (hl : l ≤ 1) (b t : ℕ) :
    pLong r q d l b t / 2^(extra q d) * number q d l ≤ 2*err r*cost r q d b t := by
  have he := err_pos hr
  have hn := row_pos hd hr hl hq
  have hr' : (0:ℝ) < r := Nat.cast_pos.mpr (by omega)
  have h : (r:ℝ)*(factor q d:ℝ)^2*(d+1)/2^(extra q d) ≤ err r := by
    rw [err,div_le_div_iff₀ (by positivity) hr',one_mul]
    have h0 : (r:ℝ)^2*(factor q d:ℝ)^2*(d+1) ≤ 2^(extra q d) := by
      exact_mod_cast change_budget hr hd hq
    linarith only [h0]
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (mul_le_mul (by linarith [err_low hr] : 1+err r ≤ 2) h (by positivity) (by norm_num))
    (cost_nonneg r q d b t))
  unfold pLong
  apply le_of_eq
  field_simp

lemma repair_cost (hr : 64 ≤ r) (hd : 16*r ≤ d) (q l b t : ℕ) :
    (1+(d:ℝ)/spanLen r b)*(3/2^tailBits q d)*number q d l ≤ err r*cost r q d b t := by
  have hrr : (64:ℝ) ≤ r := by exact_mod_cast hr
  have hr' : (0:ℝ) < r := by linarith
  have hdd : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hd' : 1 ≤ (d:ℝ)*(b+2+(logSize q d:ℝ)) :=
    one_le_mul_of_one_le_of_one_le hdd (by linarith [(Nat.cast_nonneg (α:=ℝ) b),
      (Nat.cast_nonneg (α:=ℝ) (logSize q d))])
  have h : 3 ≤ err r*cost r q d b t := by
    rw [err,one_div,inv_mul_eq_div,le_div_iff₀ hr',cost]
    nlinarith [mul_le_mul_of_nonneg_left hd' (sq_nonneg (r:ℝ))]
  have hL : (1:ℝ) ≤ spanLen r b := by
    exact_mod_cast (show 1 ≤ spanLen r b by unfold spanLen; nlinarith)
  have he : (1+(d:ℝ))*number q d l ≤ 2^tailBits q d := by
    rw [tailBits,add_comm (reserve q d),pow_add,add_comm 1]
    exact_mod_cast Nat.mul_le_mul (show d+1 ≤ 2^d from Nat.lt_two_pow_self) (number_le q d l)
  apply le_trans _ h
  rw [← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [he,mul_le_mul_of_nonneg_right (div_le_self (Nat.cast_nonneg (α:=ℝ) d) hL)
    (Nat.cast_nonneg (α:=ℝ) (number q d l))]

end Cube.Rare

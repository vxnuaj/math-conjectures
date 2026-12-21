import Ferrers.Optimal
import Mathlib.Analysis.SpecialFunctions.Pow.Real
open Finset
noncomputable section
namespace Ferrers

theorem optimal_exponent (a c : ℝ) (ha : 0 < a) (ha' : a < 3) (hc : 0 < c) :
    ∃ t : ℕ, 0 < t ∧
      (∀ i, (stairs t i).card < 4*t) ∧
      (∀ i, outdegree (stairs t) i < 4*t) ∧
      ∀ D, nested D →
      Real.exp (-c * (edits (stairs t) D / (4*(t:ℝ))^2)^a) < graphR (stairs t) := by
  let b : ℝ := (16:ℝ)^a / (16*c)
  have hb : 0 < b := by unfold b;positivity
  have d := sub_pos.mpr ha'
  obtain ⟨t,ht⟩ := exists_nat_gt (b ^ (3-a)⁻¹)
  have ht' := (Real.rpow_pos_of_pos hb _).trans ht
  have p : 0 < t := by exact_mod_cast ht'
  have e := Real.rpow_lt_rpow (Real.rpow_pos_of_pos hb _).le ht d
  rw [← Real.rpow_mul hb.le,inv_mul_cancel₀ d.ne',Real.rpow_one,Real.rpow_sub ht',
    show (3:ℝ) = ↑(3:ℕ) from by norm_num,Real.rpow_natCast] at e
  obtain ⟨hrow,hcol,low,up⟩ := obstruction t p
  refine ⟨t,p,hrow,hcol,fun D hn => lt_of_lt_of_le (Real.exp_lt_exp.mpr ?_) up⟩
  have he : 1/(16*(t:ℝ)) ≤ edits (stairs t) D / (4*(t:ℝ))^2 := by
    refine le_trans ?_ (div_le_div_of_nonneg_right (low D hn) (sq_nonneg _))
    field_simp
    norm_num
  refine lt_of_le_of_lt (mul_le_mul_of_nonpos_left
    (Real.rpow_le_rpow (by positivity) he ha.le) (neg_nonpos.mpr hc.le)) ?_
  rw [Real.div_rpow (by norm_num) (by positivity),Real.one_rpow,
    Real.mul_rpow (by norm_num) ht'.le]
  unfold b at e
  have h16 : 0 < (16:ℝ)^a := by positivity
  have hta : 0 < (t:ℝ)^a := by positivity
  field_simp at e ⊢
  linarith only [e]
end Ferrers

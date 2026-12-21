import SmallCaps.GrahamSine

noncomputable section
namespace SmallCaps.GV
open Real Finset MeasureTheory Filter Topology
variable {x y t v u α b : ℝ} {n : ℕ}

/-! Comparison for y>0, first on a finite geometric sum. Holding the
endpoint correction fixed avoids differentiating a series at α=0. -/

def bern (α : ℝ) := α/(1-exp (-α))
def packet (α y : ℝ) (j : ℕ) :=
  exp (-α*j)*(1/(y-j)^2 - α/(y-j) + α/y)
def charged (y : ℝ) (j : ℕ) (t : ℝ) := exp (t*(y-j)) * (1/(y-j)^2-t/(y-j))
def truncSum (n : ℕ) (α y t : ℝ) :=
  (∑ j ∈ range n, charged y j t)+exp (t*y)*bern α/y

theorem one_exp_pos (h : 0 < α) : 0 < 1-exp (-α) :=
  sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos h))

theorem bern_one (h : 0 < α) : 1 ≤ bern α := by
  rw [bern,one_le_div (one_exp_pos h)]
  linarith only [add_one_le_exp (-α)]

theorem bern_deriv (h : 0 < α) : HasDerivAt bern
    ((1-exp (-α)-α*exp (-α))/(1-exp (-α))^2) α := by
  have he : HasDerivAt (fun t => 1-exp (-t)) (exp (-α)) α := by
    convert (((hasDerivAt_id' α).neg).exp).const_sub 1 using 1 <;> try rfl
    simp only [Pi.neg_apply]
    ring
  convert (hasDerivAt_id' α).fun_div he (one_exp_pos h).ne' using 1 <;> try rfl
  ring

theorem bern_mono : MonotoneOn bern (Set.Ioi 0) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ioi _)
  · exact fun _ h => (bern_deriv h).continuousAt.continuousWithinAt
  · exact fun _ h => (bern_deriv (interior_subset h)).differentiableAt.differentiableWithinAt
  intro x hx
  have h : 0 < x := interior_subset hx
  rw [(bern_deriv h).deriv]
  apply div_nonneg _ (sq_nonneg _)
  rw [exp_neg]
  have hp := exp_pos x
  field_simp
  linarith only [add_one_le_exp x]

theorem geom (n : ℕ) (h : 0 < α) :
    α * (∑ j ∈ range n, exp (-α*j)) = bern α*(1-exp (-α*n)) := by
  have he (j : ℕ) : exp (-α*j) = exp (-α)^j := by rw [mul_comm,exp_nat_mul]
  simp_rw [he]
  rw [geom_sum_eq (ne_of_lt (sub_pos.mp (one_exp_pos h))),bern]
  have hp := one_exp_pos h
  have hn : exp (-α)-1 ≠ 0 := by linarith
  field_simp
  ring

theorem charged_deriv (hy : numerator y ≠ 0) (t : ℝ) (j : ℕ) :
    HasDerivAt (charged y j) (-exp (t*y)*(t*exp (-t*j))) t := by
  have h := hasDerivAt_id' t
  have hp := off_grid hy j
  convert ((h.mul_const (y-j)).exp).fun_mul
    ((h.div_const (y-j)).const_sub (1/(y-j)^2)) using 1 <;> try rfl
  rw [show t*(y-j) = t*y+-t*j by ring,exp_add]
  field_simp
  ring

theorem truncSum_mono (n : ℕ) (h : 0 < α) (hy : numerator y ≠ 0) :
    MonotoneOn (truncSum n α y) (Set.Icc 0 α) := by
  have hp : y ≠ 0 := by simpa using off_grid hy 0
  have hd (t : ℝ) : HasDerivAt (truncSum n α y)
      (-exp (t*y)*(t * ∑ j ∈ range n, exp (-t*j)) + exp (t*y)*bern α) t := by
    have h₁ := HasDerivAt.fun_sum (u := range n) (fun i _ => charged_deriv hy t i)
    have h₂ := (((((hasDerivAt_id' t).mul_const y).exp).mul_const (bern α)).div_const y)
    convert h₁.fun_add h₂ using 1 <;> try rfl
    rw [← mul_sum,← mul_sum]
    field_simp
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
  · exact fun t _ => (hd t).continuousAt.continuousWithinAt
  · exact fun t _ => (hd t).differentiableAt.differentiableWithinAt
  intro t ht
  rw [interior_Icc] at ht
  rw [(hd t).deriv,geom _ ht.1]
  have hi := bern_mono ht.1 h ht.2.le
  have hj := mul_nonneg (show 0 ≤ bern t by linarith only [bern_one ht.1]) (exp_pos (-t*n)).le
  linarith only [mul_le_mul_of_nonneg_left hi (exp_pos (t*y)).le,
    mul_nonneg (exp_pos (t*y)).le hj]

theorem truncSum_bound (n : ℕ) (h : 0 < α) (hp : 0 < y) (hy : numerator y ≠ 0) :
    (∑ j ∈ range n, 1/(y-(j:ℝ))^2)+1/y ≤
      exp (α*y)*((∑ j ∈ range n, packet α y j)+bern α*exp (-α*n)/y) := by
  have hm := truncSum_mono n h hy (Set.left_mem_Icc.mpr h.le) (Set.right_mem_Icc.mpr h.le) h.le
  simp only [truncSum,charged,zero_mul,exp_zero,zero_div,sub_zero,one_mul] at hm
  have he (j : ℕ) : exp (α*(y-j)) * (1/(y-j)^2-α/(y-j)) =
      exp (α*y)*packet α y j - exp (α*y)/y*(α * exp (-α*j)) := by
    rw [packet,show α*(y-j) = α*y+-α*j by ring,exp_add]
    ring
  simp_rw [he] at hm
  rw [sum_sub_distrib,← mul_sum,← mul_sum,← mul_sum,geom _ h] at hm
  have hl := div_le_div_of_nonneg_right (bern_one h) hp.le
  simp only [div_eq_mul_inv] at hm hl ⊢
  linarith only [hm,hl]

end SmallCaps.GV


import SmallCaps.GrahamPositive

noncomputable section
namespace SmallCaps.GV
open Real Finset MeasureTheory Filter Topology
variable {x y t v u α b : ℝ} {n : ℕ}

def debt (y α : ℝ) (j : ℕ) :=
  exp (-α*j)*exp α*(1/(y-j)-1/y)

theorem debt_nonneg (hy : y < 0) (α : ℝ) (j : ℕ) : 0 ≤ debt y α j := by
  have hp : y-j < 0 := by linarith only [hy,Nat.cast_nonneg (α := ℝ) j]
  have h : 0 ≤ 1/(y-j)-1/y := by
    rw [div_sub_div _ _ hp.ne hy.ne]
    exact div_nonneg (by linarith only [Nat.cast_nonneg (α := ℝ) j])
      (mul_nonneg_of_nonpos_of_nonpos hp.le hy.le)
  exact mul_nonneg (by positivity) h

theorem debt_step (hy : y < 0) (α : ℝ) (j : ℕ) :
    debt y α (j+1) - debt y α j ≤ packet α y j := by
  have hp : y-j < 0 := by linarith only [hy,Nat.cast_nonneg (α := ℝ) j]
  have h : 1/(y-(j+1))-1/(y-j) ≤ 1/(y-j)^2 := by
    have h₁ : y-(j+1) < 0 := by linarith
    rw [div_sub_div _ _ h₁.ne hp.ne,div_le_div_iff₀
      (mul_pos_of_neg_of_neg h₁ hp) (sq_pos_of_ne_zero hp.ne)]
    linarith
  have hd : 0 ≤ 1/(y-j)-1/y := nonneg_of_mul_nonneg_right (debt_nonneg hy α j) (by positivity)
  have he := mul_le_mul_of_nonneg_right (add_one_le_exp α) hd
  rw [debt,debt,packet,Nat.cast_succ,← exp_add,show -α*((j:ℝ)+1)+α = -α*j by ring,mul_assoc,
    ← mul_sub]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  simp only [div_eq_mul_inv] at h he ⊢
  linarith only [h,he]

theorem negative_packets (hy : y < 0) (α : ℝ) (n : ℕ) :
    0 ≤ ∑ j ∈ range n, packet α y j := by
  have h := sum_le_sum (s := range n) (fun j _ => debt_step hy α j)
  rw [sum_range_sub] at h
  simpa [debt] using (sub_le_iff_le_add.mp h).trans' (debt_nonneg hy α n)

theorem packet_limit (hp : 0 < y) (hy : numerator y ≠ 0) (h : 0 < α)
    (hu : Tendsto (fun n => numerator y * (∑ j ∈ range n, packet α y j)) atTop (𝓝 u)) :
    π^2 * exp (-α*y) ≤ u := by
  have hs := sine_limit (-2*y-1)
  have hg : Tendsto (fun n : ℕ => exp (-α*n)) atTop (𝓝 0) := by
    simp_rw [mul_comm (-α),exp_nat_mul]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (exp_pos _).le (sub_pos.mp (one_exp_pos h))
  have hl : Tendsto (fun n : ℕ => sineIntegral (2*y+1)+sineIntegral (-2*y-1+2*n)+numerator y/y)
      atTop (𝓝 (sineIntegral (2*y+1)+π^2/2+numerator y/y)) :=
    (hs.const_add _).add_const _
  have hr : Tendsto (fun n => exp (α*y)*(numerator y*(∑ j ∈ range n, packet α y j)
      + numerator y*bern α*exp (-α*n)/y)) atTop (𝓝 (exp (α*y)*u)) := by
    simpa only [mul_zero,zero_div,add_zero] using
      (hu.add ((hg.const_mul (numerator y*bern α)).div_const y)).const_mul (exp (α*y))
  rw [neg_mul,exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _),mul_comm u]
  apply (lattice_bound hp).trans
  apply le_of_tendsto_of_tendsto hl hr
  refine Eventually.of_forall fun n => ?_
  have ha := mul_le_mul_of_nonneg_left (truncSum_bound n h hp hy) (numerator_nonneg y)
  rw [mul_add,lattice_sum hy,show 2*y+1-2*n=-(-2*y-1+2*n) by ring,
    sine_antisymm,sub_neg_eq_add] at ha
  apply le_trans (b := numerator y*(exp (α*y)*
    ((∑ j ∈ range n, packet α y j)+bern α*exp (-α*n)/y))) _ (le_of_eq (by ring))
  rw [mul_one_div] at ha
  exact ha

end SmallCaps.GV


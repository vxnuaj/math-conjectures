import SmallCaps.SineKernel

noncomputable section
namespace SmallCaps.GV
open Real Finset MeasureTheory Filter Topology
variable {x y t v u α b : ℝ} {n : ℕ}

/-! The tent integral for an off-grid point. The two-sided sum
identity is obtained here from the earlier sine integral limit. -/

def numerator (y : ℝ) := (1-cos (2*π*y))/2

theorem numerator_nonneg (y : ℝ) : 0 ≤ numerator y := by
  unfold numerator
  linarith only [cos_le_one (2*π*y)]

theorem numerator_step (y : ℝ) : numerator (y+1) = numerator y := by
  rw [numerator,numerator,show 2*π*(y+1)=2*π*y+2*π by ring,cos_add_two_pi]

theorem numerator_add (y : ℝ) (n : ℕ) : numerator (y+n) = numerator y := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ,← add_assoc,numerator_step,ih]

theorem numerator_sub (y : ℝ) (n : ℕ) : numerator (y-n) = numerator y := by
  simpa only [sub_add_cancel] using (numerator_add (y-n) n).symm

theorem off_grid (hy : numerator y ≠ 0) (n : ℕ) : y-n ≠ 0 := by
  intro h
  apply hy
  rw [← numerator_sub y n,h]
  simp [numerator]

theorem tent_general (hy : y ≠ 0) :
    (∫ v in (0:ℝ)..π, (π-v)*cos (y*v)) = (1-cos (y*π))/y^2 := by
  rcases hy.lt_or_gt with h|h
  · simpa only [neg_mul,cos_neg,neg_sq] using tent_cos (neg_pos.mpr h)
  exact tent_cos h

theorem sine_antisymm (y : ℝ) : sineIntegral (-y) = -sineIntegral y := by
  unfold sineIntegral sineWave
  simp only [neg_mul,sin_neg,mul_neg,intervalIntegral.integral_neg]

theorem lattice_step (hy : y ≠ 0) :
    sineIntegral (2*y+1) - sineIntegral (2*y-1) = numerator y / y^2 := by
  rw [sineIntegral,sineIntegral,← intervalIntegral.integral_sub
    (sineWave_integrable _) (sineWave_integrable _)]
  have he : ∀ v ∈ Set.Ioo (0:ℝ) π, sineWave (2*y+1) v - sineWave (2*y-1) v =
      2 * ((π-v)*cos (2*y*v)) := by
    intro v hv
    have hp := sin_pos_of_pos_of_lt_pi hv.1 hv.2
    rw [sineWave,sineWave,← mul_sub,sin_sub_sin,
      show ((2*y+1)*v-(2*y-1)*v)/2=v by ring,
      show ((2*y+1)*v+(2*y-1)*v)/2=2*y*v by ring]
    field_simp
  rw [intervalIntegral.integral_congr_Ioo_of_le pi_pos.le (fun v hv => he v hv),
    intervalIntegral.integral_const_mul,tent_general (mul_ne_zero two_ne_zero hy),
    numerator,show 2*y*π=2*π*y by ring]
  ring

theorem lattice_sum (hy : numerator y ≠ 0) (n : ℕ) :
    numerator y * (∑ j ∈ range n, 1 / (y-(j:ℝ))^2) =
      sineIntegral (2*y+1) - sineIntegral (2*y+1-2*n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := lattice_step (off_grid hy n)
    rw [numerator_sub] at h
    rw [sum_range_succ,mul_add,ih,mul_one_div,← h,Nat.cast_succ,
      show 2*(y-n)+1=2*y+1-2*n by ring,
      show 2*(y-n)-1=2*y+1-2*(n+1) by ring]
    ring

theorem lattice_bound (hy : 0 < y) :
    π^2 ≤ sineIntegral (2*y+1)+π^2/2+numerator y/y := by
  have h := sine_bound (show 0 < 2*y+1 by positivity)
  rw [mul_add π (2*y),mul_one,cos_add_pi,show π*(2*y)=2*π*y by ring] at h
  have h₁ : sineTail (2*y+1) ≤ 1/(2*y) := by
    apply (sub_le_self _ (by positivity : 0 ≤ 1/(3*(2*y+1)*(2*y+1+1)^2))).trans
    exact one_div_le_one_div_of_le (by positivity) (by linarith only [])
  have h₂ := mul_le_mul_of_nonneg_right h₁
    (show 0 ≤ 1+ -cos (2*π*y) by linarith only [cos_le_one (2*π*y)])
  have he : 1/(2*y)*(1+ -cos (2*π*y)) = numerator y/y := by
    unfold numerator
    ring
  linarith only [h,h₂,he]

end SmallCaps.GV


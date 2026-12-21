import SmallCaps.PinelisFamily

noncomputable section
namespace SmallCaps.Binomial
open Real Finset SmallCaps.Tilt SmallCaps.GV
variable {n m i j k : ℕ} {x y t : ℝ}

theorem top_three (k : ℕ) :
    mass (k+2) k + mass (k+2) (k+1) + mass (k+2) (k+2) =
      (((k:ℝ)+2)*(k+1)/2 + (k+2)+1)/2^(k+2) := by
  have h₁ := mass_right (show k ≤ k+2 by omega)
  have h₂ := mass_right (show k+1 ≤ k+2 by omega)
  have he : mass (k+2) (k+2) = 1/2^(k+2) := by simp [mass]
  have hm : mass (k+2) (k+1) = (k+2:ℝ)/2^(k+2) := by
    rw [he] at h₂
    push_cast at h₂
    linear_combination -h₂
  rw [hm] at h₁
  push_cast at h₁
  rw [hm,he]
  linear_combination -(1/2)*h₁

theorem top_three_lower (ht : t*√((k+2:ℕ):ℝ) ≤ level (k+2) k) :
    (((k:ℝ)+2)*(k+1)/2 + (k+2)+1)/2^(k+2) ≤ upperTail (equalRow (k+2)) t := by
  have h₁ := ht.trans (level_mono (k+2) (show k ≤ k+1 by omega))
  have h₂ := ht.trans (level_mono (k+2) (show k ≤ k+2 by omega))
  rw [← top_three,row_law (by omega),sum_range_succ,sum_range_succ,sum_range_succ,
    if_pos h₂,if_pos h₁,if_pos ht]
  have hh : 0 ≤ ∑ i ∈ range k, if t*√((k+2:ℕ):ℝ) ≤ level (k+2) i then mass (k+2) i else 0 := by
    apply sum_nonneg
    intro i _
    split
    · exact mass_nn _ _
    exact le_rfl
  linarith only [hh]

theorem large_level (hn : 3 ≤ n) :
    pinLevel n * √((n+5:ℕ):ℝ) ≤ level (n+5) (n+3) := by
  have he : level (n+5) (n+3) = (n:ℝ)+1 := by unfold level; push_cast; ring
  have hp : (3:ℝ) ≤ n := by exact_mod_cast hn
  rw [he]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_sqrt (by positivity),Nat.cast_add,Nat.cast_ofNat]
  apply le_of_mul_le_mul_left _ (show 0 < (n:ℝ) by linarith only [hp])
  rw [← mul_assoc,pin_square (by omega)]
  linarith only [hp]

theorem large_lose (hn : 21 ≤ n) :
    pinMass n ≤ upperTail (equalRow (n+5)) (pinLevel n) := by
  apply le_trans _ (top_three_lower (k := n+3) (large_level (by omega)))
  have hp : (21:ℝ) ≤ n := by exact_mod_cast hn
  unfold pinMass
  push_cast
  rw [show n+3+2=n+1+4 by omega,pow_add _ (n+1) 4]
  field_simp
  nlinarith only [hp]

end SmallCaps.Binomial


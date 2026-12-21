import Mathlib.Combinatorics.Additive.AP.Three.Behrend

/-! Progression-free sets on a power scale for the interpolation obstruction. -/

open Finset Real
namespace Ferrers.Stab.Compression

theorem sqrt_gap {m δ x : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hx : 0 ≤ x)
    (D : ℝ) (h : (2 * δ * D + 16 * m) / δ^2 < x) :
    D + 4 * √(m*x) < δ*x := by
  have e := Real.sq_sqrt (mul_nonneg hm.le hx)
  have u := mul_lt_mul_of_pos_left ((div_lt_iff₀ (sq_pos_of_pos hδ)).mp h) hm
  apply (mul_lt_mul_iff_right₀ (show 0 < 2 * δ * m by positivity)).mp
  linarith only [u, sq_nonneg (δ * √(m*x) - 4*m), congrArg (δ^2 * ·) e]

theorem behrend_power (m : ℕ) (hm : 0 < m) (a C D : ℝ)
    (ha : 1 / ((m:ℝ)+1) < a) (hC : 0 < C) (hD : 0 < D) (N : ℕ) :
    ∃ n : ℕ, N < n ∧ 2 ∣ n ∧
      C / (((n:ℝ)^(m+1) / 2)^a) <
        (rothNumberNat (n^m):ℝ) / (2 * (D*n)^(m+1)) := by
  let δ := a * ((m:ℝ)+1) - 1
  have hδ : 0 < δ := sub_pos.mpr ((div_lt_iff₀ (by positivity)).mp ha)
  let L := log C + ((m:ℝ)+1) * log D + (a+1) * log 2
  obtain ⟨k,hk⟩ := exists_nat_gt (exp ((2 * δ * L + 16 * m) / δ^2))
  let n := 2*(N+k+1)
  have hn : N < n := by unfold n; omega
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.zero_le N |>.trans_lt hn)
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hl : (2 * δ * L + 16 * m) / δ^2 < log n := by
    rw [Real.lt_log_iff_exp_lt hp]
    exact hk.trans_le (Nat.cast_le.mpr (by unfold n; omega))
  have g := sqrt_gap (Nat.cast_pos.mpr hm) hδ (Real.log_nonneg hn') L hl
  refine ⟨n,hn,⟨N+k+1,rfl⟩,?_⟩
  apply lt_of_lt_of_le _ (div_le_div_of_nonneg_right Behrend.roth_lower_bound (by positivity))
  rw [Nat.cast_pow]
  rw [← Real.log_lt_log_iff (by positivity) (by positivity),
      Real.log_div hC.ne' (by positivity), Real.log_rpow (by positivity),
      Real.log_div (by positivity) (by norm_num), Real.log_pow,
      Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_exp, Real.log_pow, Real.log_mul (by norm_num) (by positivity), Real.log_pow,
      Real.log_mul hD.ne' hp.ne', Nat.cast_add, Nat.cast_one]
  unfold L δ at g
  linarith only [g]

/-- The number of independent diagonal constraints beats every candidate
power above the reciprocal of the number of lower axes, at arbitrarily
large sample sizes. The side length and sample size use natural arithmetic. -/
theorem large_free (m : ℕ) (hm : 0 < m) (a C : ℝ)
    (ha : 1 / ((m:ℝ) + 1) < a) (hC : 0 < C) (M₀ : ℕ) :
    ∃ n : ℕ, 0 < n ∧
      let r := n^m
      let N := (4*m+2)*n
      let M := n*r/2
      M₀ < M ∧ ∃ B : Finset ℕ, (∀ b ∈ B, b < r) ∧
        (∀ b ∈ B, ∀ c ∈ B, ∀ e ∈ B, c+e = 2*b → c = b) ∧
        C/(M:ℝ)^a < (B.card:ℝ)/(2*(N:ℝ)^(m+1)) := by
  obtain ⟨n,hn,even,h⟩ := behrend_power m hm a C ((4*m+2:ℕ):ℝ)
    ha hC (by positivity) (2*M₀+1)
  have hp : 0 < n := by omega
  have e : n * n^m = n^(m+1) := (pow_succ' n m).symm
  obtain ⟨B,hB,hcard,free⟩ := rothNumberNat_spec (n^m)
  refine ⟨n,hp,?_,B,fun b hb => mem_range.mp (hB hb),?_,?_⟩
  · have := Nat.le_mul_of_pos_right n (pow_pos hp m)
    omega
  · intro b hb c hc z hz he
    exact free hc hb hz (by simpa only [two_mul] using he)
  · rw [Nat.cast_div (dvd_mul_of_dvd_left even _) (by norm_num),e,Nat.cast_pow,
        Nat.cast_ofNat,hcard,Nat.cast_mul]
    exact h

end Ferrers.Stab.Compression

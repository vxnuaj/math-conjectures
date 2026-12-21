module
public import PlanarCover.EndLimit
import Mathlib.Tactic.FieldSimp
/-! Scalar optimization for the marked construction. -/
@[expose] public section
noncomputable section
namespace Cover.Voltage.Strip
open Real

def allowance (k : ℕ) : ℝ := endCoefficient*(k:ℝ)^(4/3:ℝ)+8*k

lemma end_range : 0 < endCoefficient ∧ endCoefficient ≤ 1/4 := by
  have e : endCoefficient^3 = 1/432 := by
    rw [endCoefficient,div_pow,mul_pow,cube_power _ (by norm_num)]
    norm_num
  exact ⟨lt_trans (by norm_num) strict_end,
    le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (by norm_num)
      (by rw [e];norm_num)⟩

lemma allowance_lower (k : ℕ) : 8*(k:ℝ) ≤ allowance k := by
  have := end_range.1
  exact le_add_of_nonneg_left (by positivity)

private lemma optimum_core {x y s R : ℝ} (hx : 0 < x) (hy : 0 < y) (hs : 0 ≤ s)
    (b : 2/x+s^3/y^2 ≤ R) :
    s ≤ endCoefficient*(x+y)^(4/3:ℝ)*R := by
  have hr : 0 < R := lt_of_lt_of_le (by positivity) b
  have p : 0 ≤ (x+y)^4*R^3-432*s^3 := by
    have id : (x+y)^4*R^3-432*s^3 =
        (x-y)^2*((x+y)^2+4*x*y)*R^3 +
        16*x^2*y^2*(1/x-s^3/y^2)^2*(8/x+s^3/y^2) +
        16*x^2*y^2*(R^3-(2/x+s^3/y^2)^3) := by
      field_simp
      ring
    rw [id]
    have j := sub_nonneg.mpr (pow_le_pow_left₀ (by positivity) b 3)
    positivity
  have := end_range.1
  apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (by positivity)
  rw [mul_pow,mul_pow,cube_power _ (by positivity),endCoefficient,div_pow,mul_pow,
    cube_power _ (by norm_num)]
  linarith only [p]

private lemma small_layers {K s : ℝ} (hk : 1 ≤ K) (ns : 0 ≤ s) (hs : s ≤ (K^(1/3:ℝ))^2) :
    (K+s+1)^(4/3:ℝ) ≤ K^(4/3:ℝ)+15*K := by
  let r := K^(1/3:ℝ)
  have pk : 0 < K := by linarith
  have hi : 1 ≤ r := one_le_rpow hk (by norm_num)
  have nr : 0 ≤ r := by linarith
  have eq : r^3 = K := by
    unfold r
    rw [← rpow_mul_natCast pk.le]
    norm_num
  have p : r ≤ r^2 := by nlinarith
  have v : r^2 ≤ K := by
    rw [← eq]
    exact pow_le_pow_right₀ hi (by decide)
  have t : K+s+1 ≤ (r+1)^3 := by
    change s ≤ r^2 at hs
    linarith only [hs,nr,eq,sq_nonneg r]
  have m : (K+s+1)^(4/3:ℝ) ≤ (r+1)^4 := by
    apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (by positivity)
    have pos : 0 ≤ K+s+1 := by positivity
    rw [cube_power _ pos,← pow_mul,show 4*3 = 3*4 by decide,pow_mul]
    exact pow_le_pow_left₀ pos t 4
  have a : K^(4/3:ℝ) = r^4 := by
    unfold r
    rw [← rpow_mul_natCast pk.le]
    norm_num
  rw [a]
  linarith only [m,p,v,hk,eq]

theorem allowance_opt {k : ℕ} (hk : 1 ≤ k)
    {x y s R : ℝ} (hx : 0 < x) (hy : 0 < y) (hs : 0 ≤ s)
    (b : 2/x+s^3/y^2 ≤ R) (n : x+y ≤ k+s+1) (l : s+1 ≤ k) :
    s+4 ≤ allowance k * R := by
  let K : ℝ := k
  let r := K^(1/3:ℝ)
  have o : 1 ≤ K := by unfold K; exact_mod_cast hk
  have pk : 0 < K := by linarith
  have hr : 0 < R := lt_of_lt_of_le (by positivity) b
  have ex : x ≤ 2*K := by unfold K;linarith only [n,l,hy]
  have ey : y ≤ 2*K := by unfold K;linarith only [n,l,hx]
  have h : 2 ≤ R*x := (div_le_iff₀ hx).mp
    ((le_add_of_nonneg_right (by positivity)).trans b)
  have m : 4 ≤ 4*K*R := by linarith only [h,mul_le_mul_of_nonneg_right ex hr.le]
  suffices s ≤ (endCoefficient*K^(4/3:ℝ)+4*K)*R by
    change s+4 ≤ (endCoefficient*K^(4/3:ℝ)+8*K)*R
    linarith only [this,m]
  have cp := end_range.1
  rcases le_total s (r^2) with q|q
  · apply (optimum_core hx hy hs b).trans
    apply mul_le_mul_of_nonneg_right _ hr.le
    have a := (rpow_le_rpow (by positivity) n (by norm_num : (0:ℝ) ≤ 4/3)).trans
      (small_layers o hs q)
    linarith only [mul_le_mul_of_nonneg_left a cp.le,
      mul_le_mul_of_nonneg_right end_range.2 pk.le,pk]
  have rk : r^3 = K := by
    unfold r
    rw [← rpow_mul_natCast pk.le]
    norm_num
  have rr : 1 ≤ r := one_le_rpow o (by norm_num)
  have p : K ≤ s^2 := by
    rw [← rk]
    refine le_trans (b := r^4) (pow_le_pow_right₀ rr (by decide)) ?_
    rw [show 4 = 2*2 by decide,pow_mul]
    exact pow_le_pow_left₀ (sq_nonneg _) q 2
  have z : s^3 ≤ R*y^2 := (div_le_iff₀ (sq_pos_of_pos hy)).mp
    ((le_add_of_nonneg_left (by positivity)).trans b)
  have g := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy.le ey 2) hr.le
  have f : s ≤ 4*K*R := by
    apply le_of_mul_le_mul_left _ pk
    linarith only [z,g,mul_le_mul_of_nonneg_right p hs]
  exact f.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hr.le)

end Cover.Voltage.Strip
end

module
public import PlanarCover.BoostWitness
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
/-! A finite-error lower bound on the optimal ratio. The order
parameter applies only to the undecorated graph. -/
@[expose] public section
noncomputable section
namespace Cover.Voltage
open Filter Topology Real Bands

def endCoefficient : ℝ := 1/(3*2^(4/3:ℝ))

lemma strict_end : 1/12 < endCoefficient := by
  have a : (2:ℝ)^(4/3:ℝ) < 4 := by
    apply lt_of_pow_lt_pow_left₀ (n := 3) (by norm_num)
    rw [cube_power _ (by norm_num)]
    norm_num
  rw [endCoefficient,lt_div_iff₀ (by positivity)]
  linarith only [a]

lemma end_envelope {k : ℕ} (h : 1600 ≤ k) {B : ℝ}
    (hb : ∀ u : ℕ, 4 ≤ u → 2*(2*u)^3+2 ≤ k → (2*(u:ℝ)+3)*(2*(u:ℝ))^3/3 ≤ B) :
    endCoefficient*(k:ℝ)^(4/3:ℝ) - 2*k ≤ B := by
  let n := (k+1)/2
  obtain ⟨u,hu,l,v⟩ := near_even_cube (show 66 ≤ n by unfold n; omega)
  have p : 4 ≤ u := by
    by_contra! m
    have r := Nat.pow_le_pow_left (show 2*u+3 ≤ 9 by omega) 3
    unfold n at v
    omega
  have z := hb u p (show 2*(2*u)^3+2 ≤ k by unfold n at l;omega)
  have r := near_order v
  push_cast at r
  have hi : 4*(n:ℝ) ≤ 2*k+2 := by
    exact_mod_cast (show 4*n ≤ 2*k+2 by unfold n;omega)
  have q : (2*(u:ℝ))^3 ≥ 2 := by
    have w : (8:ℝ) ≤ 2*u := by exact_mod_cast (show 8 ≤ 2*u by omega)
    linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 8) w 3]
  have t : endCoefficient*(k:ℝ)^(4/3:ℝ) ≤ (n:ℝ)^(4/3:ℝ)/3 := by
    have le : (k:ℝ) ≤ 2*n := by exact_mod_cast (show k ≤ 2*n by unfold n;omega)
    have j := rpow_le_rpow (Nat.cast_nonneg k) le (by norm_num : (0:ℝ) ≤ 4/3)
    rw [Real.mul_rpow (by norm_num) (by positivity)] at j
    rw [endCoefficient,div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [j]
  linarith only [z,r,hi,q,t]

theorem end_bound {k : ℕ} (h : 1600 ≤ k) :
    endCoefficient*(k:ℝ)^(4/3:ℝ) - 2*k ≤ optimum k :=
  end_envelope h (fun _ => boosted_bound)

theorem end_asymptotic {c : ℝ} (h : c < endCoefficient) :
    ∀ᶠ k : ℕ in atTop, c < optimum k/(k:ℝ)^(4/3:ℝ) := by
  filter_upwards [eventually_ge_atTop 1600,small_remainder.eventually
    (gt_mem_nhds (half_pos (sub_pos.mpr h)))] with k hk t
  have p : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have w : (0:ℝ) < (k:ℝ)^(4/3:ℝ) := by positivity
  change (k:ℝ)/(k:ℝ)^(4/3:ℝ) < (endCoefficient-c)/2 at t
  rw [lt_div_iff₀ w]
  linarith only [(div_lt_iff₀ w).mp t,end_bound hk]

end Cover.Voltage
end

import EvenKhintchine.Cube
import EvenKhintchine.Winner

noncomputable section
namespace EK
open Real Finset Cube
variable {n m k : ℕ} {p q c : ℝ}

theorem moment_growth (a : Fin n → ℝ) (ha : ∑ i, a i^2 = 1)
    (hp : 2 < p) (hq : p ≤ 4) : moment a p ≤ 1 + (p-2) := by
  let u := (4-p)/2
  let v := (p-2)/2
  have hu : 0 ≤ u := by unfold u;linarith
  have hv : 0 ≤ v := by unfold v;linarith
  have he : u+v=1 := by unfold u v;ring
  have h (x : ℝ) : |x|^p ≤ u*x^2 + v*x^4 := by
    have hh := geom_mean_le_arith_mean2_weighted hu hv (sq_nonneg x) (show 0 ≤ x^4 by positivity) he
    have ht : 2*u+4*v=p := by unfold u v;ring
    refine le_trans (le_of_eq ?_) hh
    rw [← sq_abs,← Even.pow_abs (by decide : Even 4) x,← rpow_natCast_mul (abs_nonneg x),
      ← rpow_natCast_mul (abs_nonneg x),← rpow_add_of_nonneg (abs_nonneg x) (by positivity)
      (by positivity)]
    push_cast;rw [ht]
  have h1 := avg_mono (fun s => h (value a s))
  rw [avg_add,avg_mul,avg_mul,avg_sq,avg_fourth,energy,ha] at h1
  change moment a p ≤ _ at h1
  have h2 : 0 ≤ ∑ i, a i^4 := by positivity
  unfold u v at h1
  linarith only [h1,mul_nonneg (sub_nonneg.mpr hp.le) h2]

namespace Transition

def axis (n : ℕ) (i : Fin (n+1)) : ℝ := if i=0 then 1 else 0

theorem axis_unit (m : ℕ) : ∑ i, axis m i ^ 2 = 1 := by simp [axis,ite_pow]

theorem axis_moment (m : ℕ) (p : ℝ) : moment (axis m) p = 1 := by
  have h (s : Signs (m+1)) : |value (axis m) s| = 1 := by
    simp only [value,axis,ite_mul,one_mul,zero_mul,sum_ite_eq',mem_univ,ite_true]
    cases hs : s 0 <;> simp [sign]
  simp [moment,h]

private theorem axis_cost {a : Fin (m+1) → ℝ} (h : a 0^2 ≤ 1/2) :
    1/4 ≤ cost (axis m) a := by
  have hh := single_le_sum (s:=univ) (f:=fun i => (axis m i ^ 2 - a i ^ 2)^2)
    (fun _ _ => sq_nonneg _) (mem_univ (0 : Fin (m+1)))
  have h1 : axis m 0 = 1 := by simp [axis]
  rw [h1,one_pow] at hh
  have h2 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) (show 1/2 ≤ 1-a 0^2 by linarith) 2
  exact le_add_of_le_of_nonneg (by linarith only [h2,hh]) (by positivity)

theorem axis_winner (hm : 2 ≤ m) (q p : ℝ) : 1/4 ≤ winnerCost q p (axis m) := by
  have h : (2:ℝ) ≤ m := by exact_mod_cast hm
  have h0 : 0 < m := by omega
  unfold winnerCost
  split
  · refine le_inf' _ _ (fun j _ => axis_cost ?_)
    rw [pad]
    split
    · norm_num
    · rw [div_pow,one_pow,sq_sqrt (by positivity),div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
  · apply axis_cost
    rw [flat,div_pow,one_pow,sq_sqrt (by positivity),div_le_div_iff₀ (by positivity) (by norm_num)]
    push_cast;linarith

theorem winner_cap (hm : 2 ≤ m) (hp : 2 < p) (hu : p < 3) (h : WinnerBound m q p c) : c ≤ 4 := by
  by_contra! hc
  have h1 := h (axis m) (axis_unit m)
  have h2 : Best m p ≤ 1 + (p-2) :=
    max_le (moment_growth _ (flat_unit (by omega)) hp (by linarith))
      (moment_growth _ (flat_unit (by omega)) hp (by linarith))
  rw [axis_moment] at h1
  have h3 : 1 < c*winnerCost q p (axis m) := by nlinarith [axis_winner hm q p]
  linarith only [h1,h2,mul_lt_mul_of_pos_left h3 (sub_pos.mpr hp)]

/-- The largest possible winning-family coefficient has order
`min 1 (|p-q| * log n)` throughout the whole subcubic interval. -/
theorem sharp_winner :
    ∃ d B : ℝ, 0 < d ∧ 0 < B ∧ ∀ᶠ k in Filter.atTop,
      ∀ q, Crossing (lengthE k) q → ∀ p ∈ Set.Ioo (2:ℝ) 3,
        WinnerBound (lengthE k) q p (d * min 1 (phaseDistance k q p)) ∧
        ∀ c, WinnerBound (lengthE k) q p c → c ≤ B * min 1 (phaseDistance k q p) := by
  obtain ⟨d,B,hd,hB,h⟩ := winner_stability
  refine ⟨d,max 4 B,hd,by positivity,?_⟩
  filter_upwards [h] with k hk q hq p hp
  obtain ⟨h1,h2⟩ := hk q hq p hp
  refine ⟨h1,fun c hc => ?_⟩
  rcases le_total 1 (phaseDistance k q p) with hl|hl
  · rw [min_eq_left hl,mul_one]
    exact (winner_cap (by unfold lengthE;omega) hp.1 hp.2 hc).trans (le_max_left ..)
  rw [min_eq_right hl]
  exact (h2 hl _ hc).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (phaseDistance_nn ..))

end Transition
end EK

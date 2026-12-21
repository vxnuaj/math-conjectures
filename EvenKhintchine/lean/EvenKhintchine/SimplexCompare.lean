import EvenKhintchine.Simplex

noncomputable section
namespace EK.Simplex
open Real Set Filter Topology
variable {n : ℕ} {p q : ℝ}

def base (x : ℝ) := 2*((x-1)/x)
def tiny (x : ℝ) := base x / (x-1)^2
def scale (x : ℝ) := x * log (base x) - 2 * log (x-1)
def compareValue (n : ℕ) (p : ℝ) := (base n)^(p/2) + (n-1:ℝ)*(tiny n)^(p/2)

theorem bases (hn : 3 ≤ n) : 1 < base n ∧ tiny n ∈ Ioo (0:ℝ) 1 := by
  have h : (3:ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (0:ℝ) < n := by linarith
  have h2 : (0:ℝ) < n-1 := by linarith
  have h3 : 1 < base n := by
    unfold base
    rw [← mul_div_assoc,lt_div_iff₀ h1]
    linarith
  refine ⟨h3,div_pos (by linarith) (by positivity),(div_lt_one (by positivity)).mpr ?_⟩
  have h4 : base n < 2 := by
    unfold base
    rw [← mul_div_assoc,div_lt_iff₀ h1]
    linarith
  nlinarith

theorem compare_eq (hn : 3 ≤ n) (p : ℝ) :
    compareValue n p - 2 = (2:ℝ)^(p/2)*(vertexValue n p - pairValue p) := by
  have h : (3:ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (0:ℝ) < n := by linarith
  have h2 : (0:ℝ) < n-1 := by linarith
  have h3 : 0 < base n := zero_lt_one.trans (bases hn).1
  rw [compareValue,tiny,div_rpow h3.le (sq_nonneg _), ← rpow_natCast_mul h2.le,
    Nat.cast_ofNat, show 2*(p/2) = p by ring,
    pairValue,vertexValue,rpow_sub (by norm_num : (0:ℝ)<2),rpow_one,
    rpow_sub h2,rpow_one,mul_sub,← mul_assoc,← mul_rpow (by norm_num) (by positivity)]
  change _ = base n^(p/2) * _ - _
  rw [mul_div_cancel₀ _ (by positivity)]
  ring

theorem compare_two (hn : 3 ≤ n) : compareValue n 2 = 2 := by
  have h : (3:ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (0:ℝ) < n := by linarith
  have h2 : (0:ℝ) < n-1 := by linarith
  norm_num [compareValue,tiny,base]
  field_simp
  ring

theorem compare_strict (hn : 3 ≤ n) : StrictConvexOn ℝ univ (compareValue n) := by
  have h : (3:ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨h1,h2,h3⟩ := bases hn
  refine ⟨convex_univ,?_⟩
  intro u _ v _ huv a b ha hb hab
  have hn' : u/2 ≠ v/2 := fun e => huv (by linarith)
  have hx := (power_convex (zero_lt_one.trans h1) h1.ne').2 (mem_univ _) (mem_univ _) hn' ha hb hab
  have hy := (power_convex h2 h3.ne).2 (mem_univ _) (mem_univ _) hn' ha hb hab
  simp only [compareValue,smul_eq_mul] at hx hy ⊢
  rw [show (a*u+b*v)/2 = a*(u/2)+b*(v/2) by ring]
  linarith only [hx,mul_lt_mul_of_pos_left hy (show 0 < (n:ℝ)-1 by linarith)]

theorem compare_deriv (hn : 3 ≤ n) :
    HasDerivAt (compareValue n) (scale n / n) 2 := by
  have h : (3:ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (0:ℝ) < n := by linarith
  have h2 : (0:ℝ) < n-1 := by linarith
  obtain ⟨h3,h4,-⟩ := bases hn
  have h5 := zero_lt_one.trans h3
  have hd := (hasDerivAt_id' (2:ℝ)).div_const 2
  have he := (HasDerivAt.const_rpow h5 hd).add ((HasDerivAt.const_rpow h4 hd).const_mul (n-1:ℝ))
  simp only [div_self (two_ne_zero (α:=ℝ)), rpow_one] at he
  convert he using 1 <;> try rfl
  rw [scale,tiny,log_div h5.ne' (by positivity),log_pow]
  push_cast
  unfold base
  field_simp
  ring

theorem scale_deriv {x : ℝ} (hx : 4 ≤ x) :
    HasDerivAt scale (log (base x) - 1/(x-1)) x := by
  have h1 : 0 < x := by linarith
  have h2 : 0 < x-1 := by linarith
  have hd := hasDerivAt_id' x
  have hb := ((hd.sub_const 1).div hd h1.ne').const_mul 2
  have he := (hd.mul (hb.log (by simp only [Pi.div_apply];positivity))).sub
    (((hd.sub_const 1).log h2.ne').const_mul 2)
  simp only [Pi.div_apply] at he
  convert he using 1 <;> try rfl
  unfold base
  field_simp
  ring

theorem scale_neg (hn : 3 ≤ n) (hu : n ≤ 6) : scale n < 0 := by
  have h : (3:ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (0:ℝ) < n := by linarith
  have h2 : (0:ℝ) < n-1 := by linarith
  have h3 := zero_lt_one.trans (bases hn).1
  have hx : base n ^ n < ((n:ℝ)-1)^2 := by interval_cases n <;> norm_num [base]
  have hh := log_lt_log (by positivity) hx
  rw [log_pow,log_pow] at hh
  push_cast at hh
  exact sub_neg.mpr hh

theorem scale_pos (hn : 7 ≤ n) : 0 < scale n := by
  have h7 : 0 < scale 7 := by
    have hx := log_lt_log (show (0:ℝ) < (7-1)^2 by norm_num)
      (show ((7:ℝ)-1)^2 < base 7 ^ 7 by norm_num [base])
    rw [log_pow,log_pow] at hx
    push_cast at hx
    exact sub_pos.mpr hx
  have hs : StrictMonoOn scale (Ici 4) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici _)
      (fun x hx => (scale_deriv hx).continuousAt.continuousWithinAt) ?_
    intro x hx
    have h : 4 ≤ x := interior_subset hx
    rw [(scale_deriv h).deriv,sub_pos]
    have h1 : 0 < x := by linarith
    have h2 : 0 < x-1 := by linarith
    have h3 := log_lt_sub_one_of_pos (by norm_num : (0:ℝ)<2/3) (by norm_num)
    rw [show (2:ℝ)/3 = (3/2:ℝ)⁻¹ by norm_num,log_inv] at h3
    have h4 : 3/2 ≤ base x := by
      rw [base,← mul_div_assoc,le_div_iff₀ h1]
      linarith
    have h5 : 1/(x-1) ≤ 1/3 := by rw [div_le_div_iff₀ h2 (by norm_num)];linarith
    exact (show 1/(x-1) < log (3/2) by linarith).trans_le (log_le_log (by norm_num) h4)
  have h : (7:ℝ) ≤ n := by exact_mod_cast hn
  exact h7.trans_le (hs.monotoneOn (by norm_num) (show 4 ≤ (n:ℝ) by linarith) h)
end EK.Simplex

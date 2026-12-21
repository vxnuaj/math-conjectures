import SmallCaps.BinomialCenter

noncomputable section
namespace SmallCaps.Binomial
open Real Finset SmallCaps.Tilt SmallCaps.GV
variable {n m i j k : ℕ} {x y t : ℝ}

def exponent (n j : ℕ) := (level n j^2-1)/(2*(n+1:ℝ))

theorem ratio_exp (hx : 0 ≤ x) : (1-x)*exp (2*x) ≤ 1+x := by
  have he := sinh_le_mul_cosh hx
  rw [sinh_eq,cosh_eq] at he
  have hi : (1-x)*exp x ≤ (1+x)*exp (-x) := by linarith only [he]
  have hh := mul_le_mul_of_nonneg_right hi (exp_pos x).le
  rw [mul_assoc,mul_assoc (1+x),← exp_add,← exp_add,neg_add_cancel,exp_zero,mul_one,← two_mul] at hh
  exact hh

theorem level_nn (hj : (n+1)/2 ≤ j) : 0 ≤ level n j := by
  apply sub_nonneg.mpr
  exact_mod_cast (show n ≤ 2*j by omega)

theorem mass_step (hj : (n+1)/2 ≤ j) (hi : j ≤ n) :
    mass n (j+1)*exp (2*((level n j+1)/(n+1:ℝ))) ≤ mass n j := by
  have hk := level_nn hj
  have he := ratio_exp (show 0 ≤ (level n j+1)/(n+1:ℝ) by positivity)
  have hh : ((n:ℝ)-j)*exp (2*((level n j+1)/(n+1:ℝ))) ≤ j+1 := by
    generalize exp (2*((level n j+1)/(n+1:ℝ))) = z at he ⊢
    unfold level at he
    field_simp at he
    linarith only [he]
  apply le_of_mul_le_mul_right _ (show 0 < (j:ℝ)+1 by positivity)
  rw [mul_right_comm,mass_right hi,mul_assoc]
  exact mul_le_mul_of_nonneg_left hh (mass_nn _ _)

theorem expo_step (n j : ℕ) :
    exponent n (j+1) = 2*((level n j+1)/(n+1:ℝ)) + exponent n j := by
  unfold exponent level
  push_cast
  field_simp
  ring

theorem weighted_atom (hn : 6 ≤ n) (hj : (n+1)/2 ≤ j) (hi : j ≤ n) :
    mass n j * √(n:ℝ) * exp (exponent n j) ≤ 81/100 := by
  induction j, hj using Nat.le_induction with
  | base =>
    have hm : level n ((n+1)/2) ≤ 1 := by
      apply sub_le_iff_le_add.mpr
      exact_mod_cast (show 2*((n+1)/2) ≤ 1+n by omega)
    have he : exponent n ((n+1)/2) ≤ 0 := by
      apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
      linarith only [pow_le_pow_left₀ (level_nn le_rfl) hm 2]
    exact (mul_le_of_le_one_right (mul_nonneg (mass_nn _ _) (sqrt_nonneg _))
      (exp_le_one_iff.mpr he)).trans (central_bound hn)
  | succ j hj ih =>
    have hh := mass_step hj (by omega)
    rw [expo_step,exp_add,← mul_assoc,mul_right_comm (mass _ _)]
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hh (sqrt_nonneg _)) (exp_pos _).le).trans (ih (by omega))

end SmallCaps.Binomial


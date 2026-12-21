import EvenKhintchine.Lift

noncomputable section
namespace EK.Hilbert
open Real Finset Cube Transition

private theorem six_formula {p : ℝ} (hp : 0 < p) :
    moment (flat 6) p =
    ((6:ℝ)^(p/2) + 6*((8:ℝ)/3)^(p/2) + 15*((2:ℝ)/3)^(p/2))/32 := by
  have h (k : ℕ) : countTerm 6 p k = (((6:ℝ)-2*k)^2/6)^(p/2) := by
    unfold countTerm
    push_cast
    rw [show ((6:ℝ)-2*k)^2/6 = |((6:ℝ)-2*k)/√6|^2 by
      rw [sq_abs,div_pow,sq_sqrt (by positivity)],← rpow_natCast_mul (abs_nonneg _)]
    norm_num;ring_nf
  rw [binomial]
  norm_num [Finset.sum_range_succ,h,Nat.choose,zero_rpow (by positivity : p/2 ≠ 0)]
  ring

theorem entropy_six : entropy (flat 6) = log 2 - (5/16)*log 3 := by
  have hd (a : ℝ) (ha : 0 < a) : HasDerivAt (fun p : ℝ => a^(p/2)) (log a*(1/2)*a) 2 := by
    simpa only [div_self (two_ne_zero (α:=ℝ)),rpow_one] using!
      HasDerivAt.const_rpow ha ((hasDerivAt_id' (2:ℝ)).div_const 2)
  have h1 := (((hd 6 (by norm_num)).add ((hd (8/3) (by norm_num)).const_mul 6)).add
    ((hd (2/3) (by norm_num)).const_mul 15)).div_const 32
  have h := (deriv_moment (flat 6)).unique (h1.congr_of_eventuallyEq
    (f₁:=moment (flat 6)) (by
      filter_upwards [lt_mem_nhds (show (0:ℝ)<2 by norm_num)] with p hp using six_formula hp))
  rw [h,log_div (by norm_num : (8:ℝ) ≠ 0) (by norm_num),log_div (by norm_num) (by norm_num),
    show (8:ℝ)=2^3 by norm_num,log_pow,show (6:ℝ)=2*3 by norm_num,log_mul (by norm_num) (by norm_num)]
  push_cast;ring

def ScalarLog (n : ℕ) (c : ℝ) :=
  ∀ a : Fin n → ℝ, energy a = 1 → entropy a + c * defect a ≤ entropy (flat n)

theorem six_cap {c : ℝ} (hc : ScalarLog 6 c) :
    c ≤ 3*log (256/243)/16 ∧ 3*log (256/243)/16 < 1/22 := by
  let a : Fin 6 → ℝ := Fin.cons 0 (Fin.cons 0 padded)
  obtain ⟨hp,hd,he,_⟩ := four_tie
  have ha : energy a = 1 := by
    simpa [a,energy,Fin.sum_univ_succ] using hp
  have hv : defect a = 1/3 := by
    rw [defect_as_sum (by decide) a ha]
    rw [defect_as_sum (by decide) padded hp] at hd
    simp only [a,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ] at hd ⊢
    push_cast at *
    linarith
  have hf : entropy a = log 2/2 := by
    unfold a;rw [entropy_zero_cons,entropy_zero_cons,he]
  have h := hc a ha
  rw [hv,hf,entropy_six] at h
  constructor
  · rw [show (256:ℝ)/243 = 2^8/3^5 by norm_num,log_div (by norm_num) (by norm_num),
      log_pow,log_pow]
    push_cast;linarith
  · linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<256/243)]

end EK.Hilbert

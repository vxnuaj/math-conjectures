import EvenKhintchine.SliceCoeff

noncomputable section
namespace EK.Slice

set_option maxHeartbeats 2800000
set_option maxRecDepth 4096

variable {n : ℕ}

theorem singleCoeff2 (hn : 6 ≤ n) :
    1*(coefficient n 1 0-coefficient n 1 2) =
      ((n:ℝ) - 2)*intensity n 1 := by
  rw [one_mul,intensity_eq (by omega)]

theorem singleCoeff3 (hn : 6 ≤ n) :
    1*(coefficient n 1 1-coefficient n 1 3) =
      (1)*intensity n 1 := by
  have h2 := intensity_eq (n:=n) (by omega) (1)
  have he := coeff_step n 1 (by omega) 1
  have hm := coeff_first (n:=n) (by omega) 1
  rw [← coefficient_zero] at hm
  norm_num at he
  have hb : ((n:ℝ)-2) ≠ 0 := by
    have ht : (6:ℝ) ≤ n := by exact_mod_cast hn
    exact (by linarith)
  apply mul_left_cancel₀ hb
  linear_combination 1 * (hm - he) + 1*1*h2

theorem singleCoeff4 (hn : 6 ≤ n) :
    1*(coefficient n 1 0-coefficient n 1 4) =
      ((n:ℝ) - 3)*intensity n 1 := by
  have h2 := singleCoeff2 hn
  have h3 := singleCoeff3 hn
  have he := coeff_step n 2 (by omega) 1
  have hm := coeff_first (n:=n) (by omega) 1
  rw [← coefficient_zero] at hm
  have hf := coeff_step n 0 (by omega) 1
  have h := intensity_eq (n:=n) (by omega) 1
  norm_num at he hf
  have hb : ((n:ℝ)-3) ≠ 0 := by
    have ht : (6:ℝ) ≤ n := by exact_mod_cast hn
    exact (by linarith)
  apply mul_left_cancel₀ hb
  linear_combination 1 * ((hf + ((n:ℝ)-1)*h) - he) + 1*1*h3 - 1*3*h2

theorem singleCoeff5 (hn : 6 ≤ n) :
    ((n:ℝ)-4)*(coefficient n 1 1-coefficient n 1 5) =
      ((n:ℝ) - 7)*intensity n 1 := by
  have h3 := singleCoeff3 hn
  have h4 := singleCoeff4 hn
  have he := coeff_step n 3 (by omega) 1
  have hm := coeff_first (n:=n) (by omega) 1
  rw [← coefficient_zero] at hm
  norm_num at he
  linear_combination 1 * (hm - he) + 1*1*h4 - 1*4*h3

theorem singleCoeff6 (hn : 6 ≤ n) :
    ((n:ℝ)-4)*(coefficient n 1 0-coefficient n 1 6) =
      ((n:ℝ)^2 - 7*(n:ℝ) + 15)*intensity n 1 := by
  have h4 := singleCoeff4 hn
  have h5 := singleCoeff5 hn
  have he := coeff_step n 4 (by omega) 1
  have hm := coeff_first (n:=n) (by omega) 1
  rw [← coefficient_zero] at hm
  have hf := coeff_step n 0 (by omega) 1
  have h := intensity_eq (n:=n) (by omega) 1
  norm_num at he hf
  have hb : ((n:ℝ)-5) ≠ 0 := by
    have ht : (6:ℝ) ≤ n := by exact_mod_cast hn
    exact (by linarith)
  apply mul_left_cancel₀ hb
  linear_combination ((n:ℝ)-4) * ((hf + ((n:ℝ)-1)*h) - he) + 1*1*h5 - ((n:ℝ)-4)*5*h4


end EK.Slice

import EvenKhintchine.SliceSpectrum

noncomputable section
namespace EK.Slice

set_option maxHeartbeats 2800000
set_option maxRecDepth 4096

open Lattice Cube

variable {n : ℕ}

/-- Walk probability on the cube with two signs removed, divided by its dimension. -/
def intensity (n : ℕ) (k : ℝ) := mass (n-2) k / ((n:ℝ)-2)

theorem mass_nn (n : ℕ) (k : ℝ) : 0 ≤ mass n k := by
  apply avg_nn
  intro s
  unfold spike
  split <;> norm_num

theorem intensity_nn (hn : 3 ≤ n) (k : ℝ) : 0 ≤ intensity n k := by
  have h : (3:ℝ) ≤ n := by exact_mod_cast hn
  exact div_nonneg (mass_nn _ _) (by linarith)

theorem intensity_eq (hn : 3 ≤ n) (k : ℝ) :
    coefficient n k 0-coefficient n k 2 = ((n:ℝ)-2)*intensity n k := by
  have h : (3:ℝ) ≤ n := by exact_mod_cast hn
  unfold intensity
  rw [mul_div_cancel₀ _ (by linarith : (n:ℝ)-2 ≠ 0)]
  obtain ⟨m,rfl⟩ : ∃ m, n=m+2 := ⟨n-2,by omega⟩
  rw [coefficient_zero,mass,← expect_step,← expect_step,coefficient,mass]
  rw [show m+2-2=m by omega]
  simp only [expect,← avg_sub]
  apply avg_congr
  intro s
  change smooth (smooth (spike k)) (walk s)-delta (delta (spike k)) (walk s)=spike k (walk s)
  unfold smooth delta
  rw [show -1+(1+walk s)=walk s by ring,show 1+(-1+walk s)=walk s by ring]
  ring

theorem farCoeff2 (hn : 6 ≤ n) (k : ℝ) :
    1*(coefficient n k 0-coefficient n k 2) =
      ((n:ℝ) - 2)*intensity n k := by
  rw [one_mul,intensity_eq (by omega)]

theorem farCoeff3 (hn : 6 ≤ n) (k : ℝ) :
    1*(coefficient n k 1-coefficient n k 3) =
      (k)*intensity n k := by
  have h2 := intensity_eq (n:=n) (by omega) (k)
  have he := coeff_step n 1 (by omega) k
  have hm := coeff_first (n:=n) (by omega) k
  rw [← coefficient_zero] at hm
  norm_num at he
  have hb : ((n:ℝ)-2) ≠ 0 := by
    have ht : (6:ℝ) ≤ n := by exact_mod_cast hn
    exact (by linarith)
  apply mul_left_cancel₀ hb
  linear_combination 1 * (hm - he) + 1*k*h2

theorem farCoeff4 (hn : 6 ≤ n) (k : ℝ) :
    ((n:ℝ)-3)*(coefficient n k 0-coefficient n k 4) =
      (k^2 + (n:ℝ)^2 - 6*(n:ℝ) + 8)*intensity n k := by
  have h2 := farCoeff2 hn k
  have h3 := farCoeff3 hn k
  have he := coeff_step n 2 (by omega) k
  have hm := coeff_first (n:=n) (by omega) k
  rw [← coefficient_zero] at hm
  have hf := coeff_step n 0 (by omega) k
  have h := intensity_eq (n:=n) (by omega) k
  norm_num at he hf
  linear_combination 1 * ((hf + ((n:ℝ)-1)*h) - he) + 1*k*h3 - 1*3*h2

theorem farCoeff5 (hn : 6 ≤ n) (k : ℝ) :
    ((n:ℝ)-3)*((n:ℝ)-4)*(coefficient n k 1-coefficient n k 5) =
      (k*(k^2 + (n:ℝ)^2 - 10*(n:ℝ) + 20))*intensity n k := by
  have h3 := farCoeff3 hn k
  have h4 := farCoeff4 hn k
  have he := coeff_step n 3 (by omega) k
  have hm := coeff_first (n:=n) (by omega) k
  rw [← coefficient_zero] at hm
  norm_num at he
  linear_combination ((n:ℝ)-3) * (hm - he) + 1*k*h4 - ((n:ℝ)-3)*4*h3

theorem farCoeff6 (hn : 6 ≤ n) (k : ℝ) :
    ((n:ℝ)-3)*((n:ℝ)-4)*((n:ℝ)-5)*(coefficient n k 0-coefficient n k 6) =
      (k^4 + k^2*(n:ℝ)^2 - 15*k^2*(n:ℝ) + 40*k^2 + (n:ℝ)^4 - 15*(n:ℝ)^3 + 85*(n:ℝ)^2 - 210*(n:ℝ) + 184)*intensity n k := by
  have h4 := farCoeff4 hn k
  have h5 := farCoeff5 hn k
  have he := coeff_step n 4 (by omega) k
  have hm := coeff_first (n:=n) (by omega) k
  rw [← coefficient_zero] at hm
  have hf := coeff_step n 0 (by omega) k
  have h := intensity_eq (n:=n) (by omega) k
  norm_num at he hf
  linear_combination ((n:ℝ)-3)*((n:ℝ)-4) * ((hf + ((n:ℝ)-1)*h) - he) + 1*k*h5 - ((n:ℝ)-4)*5*h4

theorem centerCoeff2 (hn : 10 ≤ n) :
    1*(coefficient n 1 0-coefficient n 1 2) =
      ((n:ℝ) - 2)*intensity n 1 := by
  rw [one_mul,intensity_eq (by omega)]

theorem centerCoeff3 (hn : 10 ≤ n) :
    1*(coefficient n 1 1-coefficient n 1 3) =
      (1)*intensity n 1 := by
  have h2 := intensity_eq (n:=n) (by omega) (1)
  have he := coeff_step n 1 (by omega) 1
  have hm := coeff_first (n:=n) (by omega) 1
  rw [← coefficient_zero] at hm
  norm_num at he
  have hb : ((n:ℝ)-2) ≠ 0 := by
    have ht : (10:ℝ) ≤ n := by exact_mod_cast hn
    exact (by linarith)
  apply mul_left_cancel₀ hb
  linear_combination 1 * (hm - he) + 1*1*h2

theorem centerCoeff4 (hn : 10 ≤ n) :
    1*(coefficient n 1 0-coefficient n 1 4) =
      ((n:ℝ) - 3)*intensity n 1 := by
  have h2 := centerCoeff2 hn
  have h3 := centerCoeff3 hn
  have he := coeff_step n 2 (by omega) 1
  have hm := coeff_first (n:=n) (by omega) 1
  rw [← coefficient_zero] at hm
  have hf := coeff_step n 0 (by omega) 1
  have h := intensity_eq (n:=n) (by omega) 1
  norm_num at he hf
  have hb : ((n:ℝ)-3) ≠ 0 := by
    have ht : (10:ℝ) ≤ n := by exact_mod_cast hn
    exact (by linarith)
  apply mul_left_cancel₀ hb
  linear_combination 1 * ((hf + ((n:ℝ)-1)*h) - he) + 1*1*h3 - 1*3*h2

theorem centerCoeff5 (hn : 10 ≤ n) :
    ((n:ℝ)-4)*(coefficient n 1 1-coefficient n 1 5) =
      ((n:ℝ) - 7)*intensity n 1 := by
  have h3 := centerCoeff3 hn
  have h4 := centerCoeff4 hn
  have he := coeff_step n 3 (by omega) 1
  have hm := coeff_first (n:=n) (by omega) 1
  rw [← coefficient_zero] at hm
  norm_num at he
  linear_combination 1 * (hm - he) + 1*1*h4 - 1*4*h3

theorem centerCoeff6 (hn : 10 ≤ n) :
    ((n:ℝ)-4)*(coefficient n 1 0-coefficient n 1 6) =
      ((n:ℝ)^2 - 7*(n:ℝ) + 15)*intensity n 1 := by
  have h4 := centerCoeff4 hn
  have h5 := centerCoeff5 hn
  have he := coeff_step n 4 (by omega) 1
  have hm := coeff_first (n:=n) (by omega) 1
  rw [← coefficient_zero] at hm
  have hf := coeff_step n 0 (by omega) 1
  have h := intensity_eq (n:=n) (by omega) 1
  norm_num at he hf
  have hb : ((n:ℝ)-5) ≠ 0 := by
    have ht : (10:ℝ) ≤ n := by exact_mod_cast hn
    exact (by linarith)
  apply mul_left_cancel₀ hb
  linear_combination ((n:ℝ)-4) * ((hf + ((n:ℝ)-1)*h) - he) + 1*1*h5 - ((n:ℝ)-4)*5*h4

theorem centerCoeff7 (hn : 10 ≤ n) :
    ((n:ℝ)-4)*((n:ℝ)-6)*(coefficient n 1 1-coefficient n 1 7) =
      ((n:ℝ)^2 - 13*(n:ℝ) + 57)*intensity n 1 := by
  have h5 := centerCoeff5 hn
  have h6 := centerCoeff6 hn
  have he := coeff_step n 5 (by omega) 1
  have hm := coeff_first (n:=n) (by omega) 1
  rw [← coefficient_zero] at hm
  norm_num at he
  linear_combination ((n:ℝ)-4) * (hm - he) + 1*1*h6 - 1*6*h5

theorem centerCoeff8 (hn : 10 ≤ n) :
    ((n:ℝ)-4)*((n:ℝ)-6)*(coefficient n 1 0-coefficient n 1 8) =
      ((n:ℝ)^3 - 13*(n:ℝ)^2 + 57*(n:ℝ) - 105)*intensity n 1 := by
  have h6 := centerCoeff6 hn
  have h7 := centerCoeff7 hn
  have he := coeff_step n 6 (by omega) 1
  have hm := coeff_first (n:=n) (by omega) 1
  rw [← coefficient_zero] at hm
  have hf := coeff_step n 0 (by omega) 1
  have h := intensity_eq (n:=n) (by omega) 1
  norm_num at he hf
  have hb : ((n:ℝ)-7) ≠ 0 := by
    have ht : (10:ℝ) ≤ n := by exact_mod_cast hn
    exact (by linarith)
  apply mul_left_cancel₀ hb
  linear_combination ((n:ℝ)-4)*((n:ℝ)-6) * ((hf + ((n:ℝ)-1)*h) - he) + 1*1*h7 - ((n:ℝ)-6)*7*h6

theorem centerCoeff9 (hn : 10 ≤ n) :
    ((n:ℝ)-4)*((n:ℝ)-6)*((n:ℝ)-8)*(coefficient n 1 1-coefficient n 1 9) =
      ((n:ℝ)^3 - 21*(n:ℝ)^2 + 161*(n:ℝ) - 561)*intensity n 1 := by
  have h7 := centerCoeff7 hn
  have h8 := centerCoeff8 hn
  have he := coeff_step n 7 (by omega) 1
  have hm := coeff_first (n:=n) (by omega) 1
  rw [← coefficient_zero] at hm
  norm_num at he
  linear_combination ((n:ℝ)-4)*((n:ℝ)-6) * (hm - he) + 1*1*h8 - 1*8*h7

theorem centerCoeff10 (hn : 10 ≤ n) :
    ((n:ℝ)-4)*((n:ℝ)-6)*((n:ℝ)-8)*(coefficient n 1 0-coefficient n 1 10) =
      ((n:ℝ)^4 - 21*(n:ℝ)^3 + 161*(n:ℝ)^2 - 561*(n:ℝ) + 945)*intensity n 1 := by
  have h8 := centerCoeff8 hn
  have h9 := centerCoeff9 hn
  have he := coeff_step n 8 (by omega) 1
  have hm := coeff_first (n:=n) (by omega) 1
  rw [← coefficient_zero] at hm
  have hf := coeff_step n 0 (by omega) 1
  have h := intensity_eq (n:=n) (by omega) 1
  norm_num at he hf
  have hb : ((n:ℝ)-9) ≠ 0 := by
    have ht : (10:ℝ) ≤ n := by exact_mod_cast hn
    exact (by linarith)
  apply mul_left_cancel₀ hb
  linear_combination ((n:ℝ)-4)*((n:ℝ)-6)*((n:ℝ)-8) * ((hf + ((n:ℝ)-1)*h) - he) + 1*1*h9 - ((n:ℝ)-8)*9*h8


end EK.Slice

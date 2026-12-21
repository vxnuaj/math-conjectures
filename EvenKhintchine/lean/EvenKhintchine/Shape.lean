import EvenKhintchine.Moment

/-!
Finite variational inequality used in the moving-exponent argument.
This file does not assume or assert an asymptotic expansion.
-/
noncomputable section
namespace EK.Transition
open Finset
variable {n : ℕ}

def kernel (x : ℝ) : ℝ := (1 - (x - 2*(⌊(x+1)/2⌋ : ℝ))^2)^2
def waveCost (d : Fin n → ℝ) := (∑ b, kernel (value d b)) / 2^n
def mass (d : Fin n → ℝ) := ∑ i, (d i)^2
def quartic (d : Fin n → ℝ) := ∑ i, (d i)^2 * (2+d i)^2

theorem kernel_tangent {s : ℝ} (hs : s ≤ 1) (x : ℝ) :
    1-s^2-2*(1-s)*x^2 ≤ kernel x := by
  by_cases h : x^2 < 1
  · have hf : ⌊(x+1)/2⌋ = 0 := Int.floor_eq_iff.mpr (by
      norm_num; constructor <;> nlinarith [sq_nonneg (x-1),sq_nonneg (x+1)])
    unfold kernel
    rw [hf,Int.cast_zero]
    nlinarith [sq_nonneg (s-x^2)]
  · apply le_trans _ (show 0 ≤ kernel x from sq_nonneg _)
    nlinarith [mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr (not_lt.mp h)),sq_nonneg (s-1)]

theorem wave_lower (d : Fin n → ℝ) (h : mass d ≤ 1) :
    (1-mass d)^2 ≤ waveCost d := by
  have hm := second d
  unfold moment at hm
  simp only [Real.rpow_two,sq_abs] at hm
  have he : (∑ b, value d b ^ 2) = mass d * (2:ℝ)^n :=
    (div_eq_iff (by positivity)).mp hm
  have hh := sum_le_sum (s:=univ) fun b _ => kernel_tangent h (value d b)
  rw [sum_sub_distrib, ← mul_sum, he, sum_const, card_univ, Fintype.card_fun,
    Fintype.card_bool,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat] at hh
  unfold waveCost
  rw [le_div_iff₀ (by positivity)]
  linarith only [hh]

theorem concentration (d : Fin n → ℝ) :
    mass d + 2 * ∑ i, (d i)^2*(1+d i) ≤ quartic d := by
  unfold mass quartic
  rw [mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  linarith only [mul_nonneg (sq_nonneg (d i)) (sq_nonneg (1+d i))]

theorem mass_le_quartic (d : Fin n → ℝ) (hd : ∀ i, -1 ≤ d i) :
    mass d ≤ quartic d := by
  apply le_trans _ (concentration d)
  have hh : 0 ≤ ∑ i, d i ^ 2 * (1+d i) :=
    sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (by linarith only [hd i])
  linarith only [hh]

theorem shape (d : Fin n → ℝ)
    {r : ℝ} (hr : 0 ≤ r) (hm : mass d ≤ 1) :
    min r 1 + 2 * min r 1 * mass d * (1-Real.sqrt (mass d))^2 ≤
      quartic d + r * waveCost d := by
  let u := Real.sqrt (mass d)
  have hn : 0 ≤ mass d := sum_nonneg fun _ _ => sq_nonneg _
  have hu : u ≤ 1 := (Real.sqrt_le_iff.mpr ⟨by norm_num,by simpa⟩)
  have he : mass d = u^2 := (Real.sq_sqrt hn).symm
  have ha : mass d * (2-u)^2 ≤ quartic d := by
    unfold mass quartic
    rw [sum_mul]
    apply sum_le_sum
    intro i _
    have hi : (d i)^2 ≤ mass d := single_le_sum (f:=fun j => (d j)^2)
      (fun j _ => sq_nonneg _) (mem_univ i)
    have hi' : |d i| ≤ u := by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hi
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    exact pow_le_pow_left₀ (by linarith) (by linarith [(abs_le.mp hi').1]) _
  have ha' : 0 ≤ quartic d := sum_nonneg fun _ _ => by positivity
  have hb := wave_lower d hm
  have hb' : 0 ≤ waveCost d := (sq_nonneg _).trans hb
  have ht : 1+2*mass d*(1-u)^2 ≤ quartic d + waveCost d := by
    rw [he] at ha hb ⊢
    linarith only [ha,hb]
  have h1 := mul_le_mul_of_nonneg_left ht (le_min hr zero_le_one)
  linarith only [h1, mul_le_mul_of_nonneg_right (min_le_left r 1) hb',
    mul_le_mul_of_nonneg_right (min_le_right r 1) ha']

theorem above_one (d : Fin n → ℝ)
    {r : ℝ} (hr : 0 ≤ r) (hm : 1 ≤ mass d) :
    1 + 2 * ∑ i, (d i)^2*(1+d i) ≤ quartic d + r * waveCost d := by
  have hp : 0 ≤ waveCost d := div_nonneg
    (sum_nonneg (fun _ _ => sq_nonneg _)) (by positivity)
  linarith only [concentration d,hm,mul_nonneg hr hp]

end EK.Transition

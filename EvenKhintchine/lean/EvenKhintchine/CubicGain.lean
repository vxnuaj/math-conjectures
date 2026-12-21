import EvenKhintchine.StripError

noncomputable section
namespace EK.Strip
open Real Finset Set Cube
variable {n : ℕ} {p y z s t : ℝ} {a : Fin n → ℝ}

def bump (y z : ℝ) := (max 0 (z-y))^3

theorem sym_cubic (hy : 0 ≤ y) (hz : 0 ≤ z) :
    sym 3 y z = y^3 + 3*y*z^2 + bump y z := by
  have h (x : ℝ) : x^(3:ℝ) = x^3 := by norm_cast
  simp only [sym,h,abs_of_nonneg (add_nonneg hy hz),bump]
  rcases le_total z y with hl|hl
  · rw [abs_of_nonneg (sub_nonneg.mpr hl),max_eq_left (sub_nonpos.mpr hl)];ring
  · rw [abs_of_nonpos (sub_nonpos.mpr hl),max_eq_right (sub_nonneg.mpr hl)];ring

theorem bump_bound (hy : 0 ≤ y) (hz : z ∈ Icc (0:ℝ) 1) :
    bump y z ≤ z^3 * bump y 1 := by
  rw [bump,bump,← mul_pow]
  apply pow_le_pow_left₀ (le_max_left _ _)
  refine max_le (mul_nonneg hz.1 (le_max_left _ _)) ?_
  nlinarith only [mul_le_mul_of_nonneg_left (le_max_right 0 (1-y)) hz.1,
    mul_le_mul_of_nonneg_right hz.2 hy]

theorem cubic_gain (hy : 0 ≤ y) (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1)
    (he : s^2+t^2 = 1) : (s*t)^2 * (close y/125) ≤ gain 3 y s t := by
  have h0 : 0 ≤ bump y 1 := pow_nonneg (le_max_left _ _) _
  have h1 : close y/125 ≤ bump y 1 := by
    rw [close,hit,abs_of_nonneg hy]
    split
    · next h =>
      rw [bump,max_eq_right (by linarith : 0 ≤ 1-y)]
      linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/5)
        (show 1/5 ≤ 1-y by linarith) 3]
    · simpa using h0
  have h2 : (s*t)^2 ≤ 1-s^3-t^3 := by
    have h3 := mul_nonneg (sq_nonneg s) (sq_nonneg (1-s))
    have h4 := mul_nonneg (sq_nonneg t) (sq_nonneg (1-t))
    linarith only [h3,h4,he,congrArg (fun z => z^2) he]
  apply (mul_le_mul_of_nonneg_left h1 (sq_nonneg _)).trans
  apply (mul_le_mul_of_nonneg_right h2 h0).trans
  rw [gain,sym_cubic hy zero_le_one,sym_cubic hy le_rfl,sym_cubic hy hs.1,sym_cubic hy ht.1,
    show bump y 0 = 0 by rw [bump,max_eq_left (by linarith)];norm_num]
  linarith only [bump_bound hy hs,bump_bound hy ht,congrArg (fun z => y*z) he]

theorem gain_lower (hp : 2 < p) (hu : p ≤ 3) (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1)
    (he : s^2+t^2 = 1) (hlt : t ≤ s) (y : ℝ) :
    factor p * (s*t)^2 * (close y/125 - 12*(3-p)*kernel y) ≤ gain p y s t := by
  have hf := factor_pos hp
  have hk : 0 ≤ kernel y := by unfold kernel;positivity
  have hs' : t^2 ≤ 2*(s*t)^2 := by
    have h := pow_le_pow_left₀ ht.1 hlt 2
    nlinarith only [mul_le_mul_of_nonneg_right (show 1 ≤ 2*s^2 by linarith) (sq_nonneg t)]
  have h1 := gain_error hp hu (abs_nonneg y) hs ht he
  have h2 := mul_le_mul_of_nonneg_left (cubic_gain (abs_nonneg y) hs ht he) hf.le
  have h3 := mul_le_mul_of_nonneg_left hs' (mul_nonneg (mul_nonneg hf.le
    (sub_nonneg.mpr hu)) hk)
  have h4 : kernel |y| = kernel y := by simp [kernel]
  have h5 : close |y| = close y := by simp [close,hit]
  simp only [gain,sym_abs,fee,h4,h5,factor] at h1 h2 h3 ⊢
  linarith only [h1,h2,h3]

def Band (n : ℕ) (p : ℝ) := 2 < p ∧ p ≤ 3 ∧ (3-p)*height n ≤ 1/42000

theorem band_three (n : ℕ) : Band n 3 := by unfold Band;norm_num

theorem average_gain (hb : Band n p) (ha : ∀ i, |a i| ≤ 5/7)
    (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) (he : s^2+t^2 = 1) (hlt : t ≤ s) :
    (s*t)^2 * P a /750 ≤ avg (fun b => gain p (value a b) s t) := by
  obtain ⟨hp,hu,hb⟩ := hb
  have hf := factor_pos hp
  have h1 := avg_mono fun b => gain_lower hp hu hs ht he hlt (value a b)
  simp only [avg_mul,avg_sub,div_eq_mul_inv,avg_mul',← P_eq] at h1
  apply le_trans _ h1
  have hP : 0 ≤ P a := prob_nn ..
  have h2 : P a/250 ≤ P a * (125:ℝ)⁻¹ - 12*(3-p)*avg (fun b => kernel (value a b)) := by
    linarith only [mul_le_mul_of_nonneg_right hb hP,
      mul_le_mul_of_nonneg_left (kernel_upper ha) (sub_nonneg.mpr hu)]
  have hf' : 1/3 ≤ factor p := by unfold factor;nlinarith
  apply le_trans _ (mul_le_mul_of_nonneg_left h2 (mul_nonneg hf.le (sq_nonneg (s*t))))
  linarith only [mul_le_mul_of_nonneg_right hf' (mul_nonneg (sq_nonneg (s*t)) hP)]

end EK.Strip

import Mathlib.Analysis.Real.Pi.Bounds
import EvenKhintchine.Fourier
import EvenKhintchine.Localization
import Mathlib.NumberTheory.ZetaValues

noncomputable section
namespace EK.Transition
open Real Finset

private theorem bern4 (x : ℝ) :
    (Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli 4)).eval x =
      x^4-2*x^3+x^2-1/30 := by
  have h4 : bernoulli 4 = -1/30 := by
    rw [bernoulli_eq_bernoulli'_of_ne_one (by decide),bernoulli'_four]
  have h3 : bernoulli 3 = 0 := bernoulli_eq_zero_of_odd (by decide) (by decide)
  norm_num [Polynomial.bernoulli_def, sum_range_succ,Polynomial.map_monomial,
    Polynomial.eval_monomial,bernoulli_zero,bernoulli_one,bernoulli_two,h3,h4,Nat.choose]
  ring

theorem periodic_fourier (x : ℝ) :
    HasSum (fun k : ℕ => (1-(-1:ℝ)^k*cos (k*π*x))/(k*π)^4) (kernel x/48) := by
  let u := (x+1)/2
  have h := hasSum_one_div_nat_pow_mul_cos two_ne_zero
    (show Int.fract u ∈ Set.Icc (0:ℝ) 1 from ⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩)
  rw [show (2:ℕ)*2 = 4 by rfl,bern4] at h
  norm_num [Nat.factorial] at h
  have hπ := Real.pi_pos
  convert! ((hasSum_zeta_four.sub h).div_const (π^4)) using 1
  · funext k
    have he : cos (2*π*k*Int.fract u) = (-1:ℝ)^k*cos (k*π*x) := by
      rw [show 2*π*k*Int.fract u = k*π+k*π*x - (↑((k:ℤ)*⌊u⌋):ℝ)*(2*π) by
        rw [Int.fract];push_cast;unfold u;ring,cos_sub_int_mul_two_pi,cos_add,
        cos_nat_mul_pi,sin_nat_mul_pi,zero_mul,sub_zero]
    simp only [he,mul_pow]
    ring
  · unfold kernel
    rw [show x - 2*(⌊(x+1)/2⌋ : ℝ) = 2*Int.fract u - 1 by rw [Int.fract]; unfold u; ring]
    field_simp
    ring

theorem alternating_two :
    HasSum (fun k : ℕ => (-1:ℝ)^k/(k*π)^2) (-1/12) := by
  have h := hasSum_one_div_nat_pow_mul_cos one_ne_zero
    (show (1/2:ℝ) ∈ Set.Icc 0 1 by norm_num)
  norm_num [Nat.factorial,Polynomial.bernoulli_def, sum_range_succ,Polynomial.map_monomial,
    Polynomial.eval_monomial,bernoulli_zero,bernoulli_one,bernoulli_two,Nat.choose] at h
  have hπ := Real.pi_pos
  convert! h.div_const (π^2) using 1
  · funext k
    rw [show 2*π*k*(1/2:ℝ) = k*π by ring,cos_nat_mul_pi,mul_pow]
    ring
  · field_simp

theorem odd_four :
    HasSum (fun k : ℕ => (if Odd k then (1:ℝ) else 0)/(k*π)^4) (1/96) := by
  classical
  have hh := (periodic_fourier 0).div_const 2
  have h0 : kernel 0 = 1 := by
    have hf : ⌊((0:ℝ)+1)/2⌋ = 0 := Int.floor_eq_iff.mpr (by norm_num)
    rw [kernel,hf];norm_num
  rw [h0,show (1:ℝ)/48/2 = 1/96 by norm_num] at hh
  apply hh.congr_fun
  intro k
  rw [mul_zero, cos_zero,mul_one]
  rcases Nat.even_or_odd k with h|h
  · simp [h.neg_one_pow, Nat.not_odd_iff_even.mpr h]
  · rw [if_pos h,h.neg_one_pow]; ring

variable {n : ℕ}
def peak (d : Fin n → ℝ) (k : ℕ) := 1-(-1:ℝ)^k*cf d (k*π)

theorem peak_fourier (d : Fin n → ℝ) :
    HasSum (fun k : ℕ => peak d k/(k*π)^4) (waveCost d/48) := by
  have hh := (hasSum_sum (s:=univ) (fun (b : Fin n → Bool) _ =>
    periodic_fourier (value d b))).div_const ((2:ℝ)^n)
  rw [← sum_div,div_right_comm] at hh
  apply hh.congr_fun
  intro k
  simp_rw [show ∀ b, k*π*value d b = value d b*(k*π) by intro; ring]
  rw [← sum_div,sum_sub_distrib,← mul_sum,characteristic,sum_const,
    card_univ,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_pow,Nat.cast_ofNat]
  unfold peak
  field_simp

theorem peak_range (d : Fin n → ℝ) (k : ℕ) : peak d k ∈ Set.Icc (0:ℝ) 2 := by
  have hh : |(-1:ℝ)^k * cf d (k*π)| ≤ 1 := by
    rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,cf,abs_prod]
    exact Finset.prod_le_one (fun i _ => abs_nonneg _) fun _ _ => abs_cos_le_one _
  unfold peak
  constructor <;> linarith [(abs_le.mp hh).1,(abs_le.mp hh).2]

private theorem term_bounds {x c p : ℝ} (hx : 1 ≤ x) (hc : c ∈ Set.Icc (0:ℝ) 2)
    (hp : p ∈ Set.Icc (2:ℝ) 3) :
    c/x^(4:ℕ) ≤ c/x^(p+1) ∧ c/x^(p+1) ≤ c/x^(4:ℕ) + 2*(3-p)*(1/x^2) := by
  have hx' : 0 < x := by linarith
  have hd : 0 ≤ 3-p := by linarith [hp.2]
  have h1 : 1 ≤ x^(3-p) := Real.one_le_rpow hx hd
  have h2 := rpow_one_add_le_one_add_mul_self (show -1 ≤ x-1 by linarith)
    hd (by linarith [hp.1])
  rw [add_sub_cancel] at h2
  have he : c/x^(p+1) = c*x^(3-p)/x^4 := by
    have hv : x^4 = x^(p+1)*x^(3-p) := by
      rw [← rpow_add hx',show p+1+(3-p)=((4:ℕ):ℝ) by norm_num;ring, rpow_natCast]
    rw [hv]
    field_simp
  rw [he]
  constructor
  · exact div_le_div_of_nonneg_right (le_mul_of_one_le_right hc.1 h1) (by positivity)
  have h' := mul_le_mul hc.2 (show x^(3-p)-1 ≤ (3-p)*x^2 by
    nlinarith only [h2,mul_le_mul_of_nonneg_left (show x-1 ≤ x^2 by nlinarith) hd])
    (sub_nonneg.mpr h1) (by norm_num)
  field_simp
  linarith only [h']

/-- Uniform in the sign vector and its dimension, including the endpoint p = 2.
In these series the natural index zero contributes zero. -/
theorem moving_series (d : Fin n → ℝ) {p : ℝ} (hp : p ∈ Set.Icc (2:ℝ) 3) :
    ∃ S, HasSum (fun k : ℕ => peak d k / (k*π)^(p+1)) S ∧
      waveCost d / 48 ≤ S ∧ S ≤ waveCost d / 48 + (3-p)/3 := by
  have he : HasSum (fun k : ℕ => 1/(k*π)^2) (1/6) := by
    convert! hasSum_zeta_two.div_const (π^2) using 1
    · funext k; rw [mul_pow,div_mul_eq_div_div]
    · have := pi_pos
      field_simp
  have h := peak_fourier d
  have h' := h.add (he.mul_left (2*(3-p)))
  let f := fun k : ℕ => peak d k / (k*π)^(p+1)
  have hb (k : ℕ) : peak d k / (k*π)^4 ≤ f k ∧
      f k ≤ peak d k / (k*π)^4 + 2*(3-p)*(1/(k*π)^2) := by
    rcases Nat.eq_zero_or_pos k with hk|hk
    · simp [f,hk,zero_rpow (by linarith [hp.1] : p+1 ≠ 0)]
    have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
    exact term_bounds (one_le_mul_of_one_le_of_one_le hk' (by linarith [pi_gt_three]))
      (peak_range d k) hp
  have hf : Summable f := Summable.of_nonneg_of_le
    (fun k => div_nonneg (peak_range d k).1 (by positivity)) (fun k => (hb k).2) h'.summable
  refine ⟨_,hf.hasSum,hasSum_le (fun k => (hb k).1) h hf.hasSum,?_⟩
  linarith only [hasSum_le (fun k => (hb k).2) hf.hasSum h']

theorem series_stability [NeZero n] (d : Fin n → ℝ) (hd : ∀ i, -1 ≤ d i)
    {p r : ℝ} (hp : p ∈ Set.Icc (2:ℝ) 3) (hr : 0 ≤ r) :
    ∃ j : Fin n, (∀ i, d j ≤ d i) ∧
      min r 1 * (1 + min (mass d) (deletedCost d j)/4) ≤
        quartic d + r*(48*∑' k : ℕ, peak d k/(k*π)^(p+1)) := by
  obtain ⟨s,hs,hl,-⟩ := moving_series d hp
  obtain ⟨j,hj,h⟩ := localized_shape d hd hr
  rw [hs.tsum_eq]
  exact ⟨j,hj,h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (by linarith) hr))⟩
end EK.Transition

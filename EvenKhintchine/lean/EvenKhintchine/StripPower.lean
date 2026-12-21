import EvenKhintchine.AbsPower
import EvenKhintchine.SmallBall

noncomputable section
namespace EK.Strip
open Real Finset Set
variable {x y z q p : ℝ}

def sym (p y z : ℝ) := (|y+z|^p+|y-z|^p)/2
def sym' (p y z : ℝ) := p*(gradPower p (y+z)-gradPower p (y-z))/2
def shift (q y : ℝ) := if y ≤ 1 then 0 else y^q - y

theorem sym_neg (p y z : ℝ) : sym p (-y) z = sym p y z := by
  rw [sym,sym,show -y+z = -(y-z) by ring,show -y-z=-(y+z) by ring,abs_neg,abs_neg,add_comm]

theorem sym_abs (p y z : ℝ) : sym p |y| z = sym p y z := by
  rcases le_total 0 y with h|h
  · rw [abs_of_nonneg h]
  rw [abs_of_nonpos h,sym_neg]

theorem sym_deriv (hp : 2 < p) (y z : ℝ) : HasDerivAt (sym p y) (sym' p y z) z := by
  have h1 := (abs_power_deriv hp.le (y+z)).comp z ((hasDerivAt_id' z).const_add y)
  have h2 := (abs_power_deriv hp.le (y-z)).comp z ((hasDerivAt_id' z).const_sub y)
  convert! (h1.add h2).div_const 2 using 1
  unfold sym';ring

theorem sym_second (hp : 2 < p) (y z : ℝ) :
    HasDerivAt (sym' p y) (p*(p-1)*sym (p-2) y z) z := by
  have h1 := (gradPower_deriv hp (y+z)).comp z ((hasDerivAt_id' z).const_add y)
  have h2 := (gradPower_deriv hp (y-z)).comp z ((hasDerivAt_id' z).const_sub y)
  convert! ((h1.sub h2).const_mul p).div_const 2 using 1
  unfold sym;ring

theorem frac_sandwich (hq : 0 < q) (hu : q ≤ 1) (hx : 0 ≤ x) :
    x-(1-q)*x*(x-1) ≤ x^q ∧ x^q ≤ x+(1-q)*(1-x) := by
  constructor
  · rcases eq_or_lt_of_le hx with hx|hx
    · rw [← hx,zero_rpow hq.ne'];ring_nf;exact le_rfl
    have h := (mul_le_mul_of_nonpos_right (log_le_sub_one_of_pos hx) (sub_nonpos.mpr hu))
    have ht : 1+(x-1)*(q-1) ≤ x^(q-1) := by
      rw [rpow_def_of_pos hx]
      linarith only [h,add_one_le_exp (log x*(q-1))]
    have he := mul_le_mul_of_nonneg_left ht hx.le
    rw [rpow_sub_one hx.ne',mul_div_cancel₀ _ hx.ne'] at he
    linarith only [he]
  · have he := rpow_one_add_le_one_add_mul_self
      (show -1 ≤ x-1 by linarith) hq.le hu
    rw [show 1+(x-1)=x by ring] at he
    linarith only [he]

theorem sym_one (hy : 0 ≤ y) (hz : 0 ≤ z) :
    sym 1 y z = max y z := by
  rw [sym,rpow_one,rpow_one,abs_of_nonneg (add_nonneg hy hz)]
  rcases le_total z y with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h),max_eq_left h];ring
  rw [abs_of_nonpos (sub_nonpos.mpr h),max_eq_right h];ring

theorem near_power (hq : 0 < q) (hu : q ≤ 1) (hy : y ∈ Icc (0:ℝ) 1)
    (hz : z ∈ Icc (0:ℝ) 1) :
    |sym q y z - sym 1 y z| ≤ 1-q := by
  have h (x : ℝ) (hx : 0 ≤ x) := frac_sandwich hq hu hx
  obtain ⟨h1,h2⟩ := h _ (abs_nonneg (y+z))
  obtain ⟨h3,h4⟩ := h _ (abs_nonneg (y-z))
  have h5 : |y+z|^2+|y-z|^2-(|y+z|+|y-z|) ≤ 2 := by
    rw [sq_abs,sq_abs,abs_of_nonneg (add_nonneg hy.1 hz.1)]
    nlinarith only [mul_le_mul_of_nonneg_left hy.2 hy.1,mul_le_mul_of_nonneg_left hz.2 hz.1,
      hy.2,hz.2,abs_nonneg (y-z)]
  rw [sym,sym,rpow_one,rpow_one,abs_le]
  constructor
  · linarith only [h1,h3,mul_le_mul_of_nonneg_left h5 (sub_nonneg.mpr hu)]
  · linarith only [h2,h4,mul_nonneg (sub_nonneg.mpr hu)
      (add_nonneg (abs_nonneg (y+z)) (abs_nonneg (y-z)))]

theorem far_power (hq : 0 < q) (hu : q ≤ 1) (hy : 1 ≤ y) (hz : z ∈ Icc (0:ℝ) 1) :
    |sym q y z - y^q| ≤ (1-q)/y := by
  have hyp : 0 < y := by linarith
  let t := z/y
  have ht : 0 ≤ t := div_nonneg hz.1 hyp.le
  have ht' : t ≤ 1 := (div_le_one hyp).mpr (hz.2.trans hy)
  have e : sym q y z = y^q * ((1+t)^q+(1-t)^q)/2 := by
    rw [sym,abs_of_nonneg (add_nonneg hyp.le hz.1),abs_of_nonneg (sub_nonneg.mpr (hz.2.trans hy)),
      mul_add,← mul_rpow hyp.le (by positivity),← mul_rpow hyp.le (sub_nonneg.mpr ht'),
      mul_add,mul_sub,show y*t=z by unfold t;field_simp,mul_one]
  obtain ⟨h1,h2⟩ := frac_sandwich hq hu (show 0 ≤ 1+t by positivity)
  obtain ⟨h3,h4⟩ := frac_sandwich hq hu (sub_nonneg.mpr ht')
  have h5 : (1-q)*y^q*t^2 ≤ (1-q)/y := by
    have hh : y^q ≤ y := by simpa using rpow_le_rpow_of_exponent_le hy hu
    have h6 : t^2 ≤ (1/y)^2 := pow_le_pow_left₀ ht (div_le_div_of_nonneg_right hz.2 hyp.le) 2
    have h7 := mul_le_mul hh h6 (sq_nonneg _) hyp.le
    rw [show y*(1/y)^2=1/y by field_simp] at h7
    rw [mul_assoc,div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left h7 (sub_nonneg.mpr hu)
  rw [e,abs_le]
  constructor
  · linarith only [h5,mul_le_mul_of_nonneg_left (add_le_add h1 h3) (rpow_nonneg hyp.le q)]
  · linarith only [div_nonneg (sub_nonneg.mpr hu) hyp.le,
      mul_le_mul_of_nonneg_left (add_le_add h2 h4) (rpow_nonneg hyp.le q)]

theorem uniform_power (hq : 0 < q) (hu : q ≤ 1) (hy : 0 ≤ y) (hz : z ∈ Icc (0:ℝ) 1) :
    |sym q y z - sym 1 y z - shift q y| ≤ (1-q)*kernel y := by
  rw [shift,kernel,abs_of_nonneg hy]
  split
  · next h =>
    rw [max_eq_left h,div_one,mul_one,sub_zero]
    exact near_power hq hu ⟨hy,h⟩ hz
  · next h =>
    have h1 := le_of_not_ge h
    rw [max_eq_right h1,sym_one hy hz.1,max_eq_left (hz.2.trans h1),sub_sub_sub_cancel_right,
      ← div_eq_mul_one_div]
    exact far_power hq hu h1 hz

end EK.Strip

import EvenKhintchine.Cube
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Rational enclosures for the logarithm between 1 and 2 with both endpoints exact. -/
noncomputable section
namespace EK.Five
open Real Set
variable {x d : ℝ}

private def errLog (a b t : ℝ) := log 2 * (t*(a+b-1+t)/(a+b*t)) - log (1+t)
private def slopeNum (a b t : ℝ) :=
  log 2 * (a*(a+b-1)+2*a*t+b*t^2)*(1+t)-(a+b*t)^2

private theorem bad_slopes {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : 0 < x) (hx' : x < 1) :
    (errLog a b x < 0 → ∃ y z, 0 < y ∧ y < z ∧ z < 1 ∧
      slopeNum a b y < 0 ∧ 0 < slopeNum a b z) ∧
    (0 < errLog a b x → ∃ y z, 0 < y ∧ y < z ∧ z < 1 ∧
      0 < slopeNum a b y ∧ slopeNum a b z < 0) := by
  let g := fun t => slopeNum a b t / ((a+b*t)^2*(1+t))
  have hf (t : ℝ) (ht : 0 ≤ t) : HasDerivAt (errLog a b) (g t) t := by
    have h := hasDerivAt_id' t
    have hh := (((h.mul (h.const_add (a+b-1))).div ((h.const_mul b).const_add a)
      (by positivity)).const_mul (log 2)).sub ((h.const_add 1).log (by positivity))
    unfold errLog g slopeNum
    convert! hh using 1
    simp only [Pi.mul_apply];field_simp;ring
  obtain ⟨y,hy,h1⟩ := exists_hasDerivAt_eq_slope _ g hx
    (fun t ht => (hf t ht.1).continuousAt.continuousWithinAt) (fun t ht => hf t ht.1.le)
  obtain ⟨z,hz,h2⟩ := exists_hasDerivAt_eq_slope _ g hx'
    (fun t ht => (hf t (hx.le.trans ht.1)).continuousAt.continuousWithinAt)
    (fun t ht => hf t (hx.le.trans ht.1.le))
  have h0 : errLog a b 0=0 := by simp [errLog]
  have he : errLog a b 1=0 := by
    rw [errLog,one_mul,show a+b-1+1=a+b*1 by ring]
    rw [div_self (by positivity),one_add_one_eq_two,mul_one,sub_self]
  rw [h0,sub_zero,sub_zero] at h1
  rw [he,zero_sub] at h2
  have hy0 := hy.1
  have hz0 := hx.trans hz.1
  unfold g at h1 h2
  rw [div_eq_iff (by positivity)] at h1 h2
  constructor
  · intro h
    refine ⟨y,z,hy.1,hy.2.trans hz.1,hz.2,?_⟩
    rw [h1,h2]
    exact ⟨mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos h hx) (by positivity),
      mul_pos (div_pos (neg_pos.mpr h) (sub_pos.mpr hx')) (by positivity)⟩
  · intro h
    refine ⟨y,z,hy.1,hy.2.trans hz.1,hz.2,?_⟩
    rw [h1,h2]
    exact ⟨mul_pos (div_pos h hx) (by positivity),
      mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (neg_neg_of_pos h) (sub_pos.mpr hx'))
        (by positivity)⟩



theorem log_upper (hx : 0 < x) (hx' : x < 1) :
    log (1+x) ≤ log 2 * (x*(13+x)/(9+5*x)) := by
  suffices 0 ≤ errLog 9 5 x by
    rw [errLog,sub_nonneg] at this
    norm_num at this
    exact this
  by_contra! h
  obtain ⟨y,z,hy,hyz,hz,h1,h2⟩ :=
    (bad_slopes (by norm_num) (by norm_num) hx hx').1 h
  have ht := hy.trans hyz
  have hl : 0 < log 2 := log_pos (by norm_num)
  have hh : 0 < 117*log 2-81+(25-23*log 2-5*log 2*(y+z))*y*z := by
    have h3 : 0 ≤ 25-23*log 2-5*log 2*(y+z) := by
      linarith only [log_two_lt_d9,mul_le_mul_of_nonneg_left
        (show y+z ≤ 2 by linarith) hl.le]
    have h4 : 0 < 117*log 2-81 := by linarith only [log_two_gt_d9]
    positivity
  unfold slopeNum at h1 h2
  linarith only [mul_pos (sub_pos.mpr hyz) hh,mul_neg_of_pos_of_neg ht h1,mul_pos hy h2]

theorem log_lower (hx : 0 < x) (hx' : x < 1) :
    log 2 * (x*(10+x)/(7+4*x)) ≤ log (1+x) := by
  suffices errLog 7 4 x ≤ 0 by
    rw [errLog,sub_nonpos] at this
    norm_num at this
    exact this
  by_contra! h
  obtain ⟨y,z,hy,hyz,hz,h1,h2⟩ :=
    (bad_slopes (by norm_num) (by norm_num) hx hx').2 h
  have ht := hy.trans hyz
  have hh : 0 < log 2*(84+18*(y+z)+4*(y^2+y*z+z^2)) - 56-16*(y+z) := by
    have hm := mul_le_mul_of_nonneg_right
      (by linarith [log_two_gt_d9] : 693/1000 ≤ log 2)
      (show 0 ≤ 84+18*(y+z)+4*(y^2+y*z+z^2) by positivity)
    linarith only [hm,sq_nonneg (y+z-9/10),sq_nonneg (y-z),
      show 0 ≤ y+z by positivity,sq_nonneg (y+z)]
  unfold slopeNum at h1 h2
  linarith only [h1,h2,mul_pos (sub_pos.mpr hyz) hh]

structure Rays (x d : ℝ) : Prop where
  pos : 0 < x
  high : x < 1
  low : d/2 ≤ x
  diff : 0 ≤ d-x
  upper : 0 ≤ 4*x*(1-x) - (9+5*x)*(d-x)
  lower : 0 ≤ (7+4*x)*(d-x) - 3*x*(1-x)

theorem rays (hd : 0 < d) (hu : d < 1) (he : 1+x=(2:ℝ)^d) : Rays x d := by
  have hx : 0 < x := by linarith [one_lt_rpow (by norm_num : (1:ℝ)<2) hd]
  have hx' : x < 1 := by
    have h := rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ)<2) hu
    rw [rpow_one] at h;linarith
  have he' : log (1+x)=d*log 2 := by rw [he,log_rpow (by norm_num)]
  have h0 : d/2 ≤ x := by
    linarith [log_le_sub_one_of_pos (by linarith : 0 < 1+x),
      mul_le_mul_of_nonneg_left log_two_gt_d9.le hd.le]
  have hlo := log_lower hx hx'
  have hhi := log_upper hx hx'
  rw [he',mul_comm d] at hlo hhi
  have h1 := (le_div_iff₀ (by positivity)).mp
    (le_of_mul_le_mul_left hhi (log_pos (by norm_num)))
  have h2 := (div_le_iff₀ (by positivity)).mp
    (le_of_mul_le_mul_left hlo (log_pos (by norm_num)))
  have h3 : 0 ≤ (7+4*x)*(d-x)-3*x*(1-x) := by linarith only [h2]
  refine ⟨hx,hx',h0,?_,by linarith only [h1],h3⟩
  apply nonneg_of_mul_nonneg_right _ (by positivity : 0 < 7+4*x)
  linarith only [h3,mul_pos hx (sub_pos.mpr hx')]

end EK.Five

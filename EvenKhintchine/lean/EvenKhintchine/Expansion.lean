import EvenKhintchine.LogCos

noncomputable section
namespace EK.Transition
open Real Finset

theorem exp_between (x y : ℝ) :
    ∃ t ∈ Set.Icc (min x y) (max x y), exp x - exp y = (x-y)*exp t := by
  have hs (a b : ℝ) (h : a < b) :
      ∃ t ∈ Set.Icc a b, exp b - exp a = (b-a)*exp t := by
    obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope exp exp h continuous_exp.continuousOn
      (fun t _ => hasDerivAt_exp t)
    exact ⟨t,⟨ht.1.le,ht.2.le⟩,by rw [he,mul_div_cancel₀ _ (sub_ne_zero.mpr h.ne')]⟩
  rcases lt_trichotomy x y with h|rfl|h
  · obtain ⟨t,ht,he⟩ := hs x y h
    rw [min_eq_left h.le,max_eq_right h.le]
    exact ⟨t,ht,by linarith⟩
  · exact ⟨x,by simp,by simp⟩
  · rw [min_eq_right h.le,max_eq_left h.le]
    exact hs y x h

namespace Pattern
variable {m : ℕ} (a : Pattern m) {R u : ℝ}
def L (u : ℝ) := (∑ i, log (cos ((1+a.d i)*u))) + log (cos (a.e*u))

theorem moduli (hR : 1 ≤ R) (hw : a.w ≤ (R-1)^2) :
    |a.e| ≤ R ∧ ∀ i, |1+a.d i| ≤ R := by
  have he : |a.e| ≤ R-1 := le_of_sq_le_sq (by rw [sq_abs];exact a.w_e.trans hw) (by linarith)
  refine ⟨by linarith,fun i => ?_⟩
  have hi : |a.d i| ≤ R-1 := le_of_sq_le_sq (by rw [sq_abs];exact (a.w_i i).trans hw)
    (by linarith)
  linarith only [hi, abs_add_le (1:ℝ) (a.d i),abs_one (α:=ℝ)]

theorem central_log (hR : 1 ≤ R) (hw : a.w ≤ (R-1)^2) (hu : R*|u| ≤ 1) :
    exp (a.L u) = a.P u ∧ a.L u ≤ -((m:ℝ)*u^2)/16 ∧
    |(m:ℝ)*log (cos u) - a.L u - a.C*u^4/12| ≤ 12*R^4*u^6*a.w := by
  obtain ⟨he,hi⟩ := a.moduli hR hw
  have hu' : |u| ≤ R*|u| := le_mul_of_one_le_left (abs_nonneg _) hR
  have he' : |a.e*u| ≤ R*|u| := by rw [abs_mul];gcongr
  have hi' (i) : |(1+a.d i)*u| ≤ R*|u| := by rw [abs_mul];gcongr;exact hi i
  have h2 : (∑ i,((1+a.d i)*u)^2) + (a.e*u)^2 = (m:ℝ)*u^2 := by
    simp only [mul_pow,← sum_mul,← add_mul]
    rw [add_comm,a.active]
  constructor
  · have heq (x : ℝ) (hx : |x| ≤ R*|u|) : exp (log (cos x)) = cos x :=
      exp_log (by linarith [cos_half (hx.trans hu)])
    rw [L,P,exp_add,exp_sum,heq _ he',mul_comm]
    exact congrArg (cos (a.e*u) * ·) (prod_congr rfl fun i _ => heq _ (hi' i))
  constructor
  · have hh := sum_le_sum (s:=univ) fun i _ => log_gauss ((hi' i).trans hu)
    rw [← sum_div,sum_neg_distrib] at hh
    unfold L
    linarith only [h2,hh,log_gauss (he'.trans hu)]
  let T i := logRem ((1+a.d i)*u) - logRem u - logSlope u*(a.d i*u)
  have hT (i) : |T i| ≤ 8*(R*|u|)^4 * (a.d i*u)^2 := by
    have hh := rem_second hu (hi' i) hu'
    rwa [show (1+a.d i)*u-u = a.d i*u by ring] at hh
  have hh := (abs_sum_le_sum_abs _ univ).trans (sum_le_sum fun i _ => hT i)
  simp only [← mul_sum, mul_pow, ← sum_mul] at hh
  have h4 : (∑ i,((1+a.d i)*u)^4) + (a.e*u)^4 = (a.C+m)*u^4 := by
    simp only [mul_pow,← sum_mul,← add_mul]
    rw [← a.fourth,sub_add_cancel]
  have hTsum : (∑ i,T i) + logRem (a.e*u) - logSlope u*(a.w/2*u) =
      a.L u - (m:ℝ)*log (cos u) + a.C*u^4/12 := by
    simp only [T, logRem, sum_sub_distrib, sum_add_distrib, ← sum_div, sum_const,
      card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum, ← sum_mul, a.balance,L,w]
    linarith only [h2,h4]
  have hS := mul_le_mul_of_nonneg_right (slope_small hu hu') (abs_nonneg (a.w/2*u))
  rw [← abs_mul,abs_mul (a.w/2),abs_of_nonneg (div_nonneg a.w_nn (by norm_num))] at hS
  have hE := rem_small hu he'
  rw [show |u|^4 = (u^2)^2 by rw [show (4:ℕ)=2*2 by decide,pow_mul,sq_abs]] at hh
  rw [mul_pow R,show |u|^4 = (u^2)^2 by rw [show (4:ℕ)=2*2 by decide,pow_mul,sq_abs],
    show 8*(R^4*(u^2)^2)*|u| * (a.w/2*|u|) = 4*R^4*u^6*a.w by
      rw [mul_mul_mul_comm _ |u| _ |u|,← sq,sq_abs];ring] at hS
  rw [mul_pow R,show |u|^4 = (u^2)^2 by rw [show (4:ℕ)=2*2 by decide,pow_mul,sq_abs],
    mul_pow a.e] at hE
  rw [show (m:ℝ)*log (cos u) - a.L u - a.C*u^4/12 =
    -(a.L u - (m:ℝ)*log (cos u) + a.C*u^4/12) by ring,abs_neg,← hTsum]
  refine (abs_sub _ _).trans ?_
  have hsum := abs_add_le (∑ i,T i) (logRem (a.e*u))
  unfold w mass at hS ⊢
  linarith only [hsum,hh,hE,hS]

theorem log_gaussian_error (hR : 1 ≤ R) (hw : a.w ≤ (R-1)^2) (hu : R*|u| ≤ 1) :
    |a.L u + (m:ℝ)*u^2/2| ≤ 9*R^2*m*u^4 := by
  have h (x : ℝ) (hx : |x| ≤ R) :
      |log (cos (x*u)) + x^2*u^2/2| ≤ 9*R^2*u^4*x^2 := by
    have hh : |x*u| ≤ 1 := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_right hx (abs_nonneg _)).trans hu
    have hs := pow_le_pow_left₀ (abs_nonneg _) hx 2
    rw [sq_abs] at hs
    rw [← mul_pow]
    refine (log_approx hh).trans ?_
    linarith only [mul_le_mul_of_nonneg_right hs (show 0 ≤ u^4*x^2 by positivity)]
  obtain ⟨he,hi⟩ := a.moduli hR hw
  have hh := (abs_sum_le_sum_abs _ univ).trans (sum_le_sum fun i _ => h _ (hi i))
  rw [sum_add_distrib,← sum_div,← sum_mul,← mul_sum] at hh
  rw [L,← a.active,show (∑ i, log (cos ((1+a.d i)*u))) + log (cos (a.e*u)) +
    (a.e^2 + (∑ i,(1+a.d i)^2))*u^2/2 =
    ((∑ i, log (cos ((1+a.d i)*u))) + (∑ i,(1+a.d i)^2)*u^2/2) +
    (log (cos (a.e*u))+a.e^2*u^2/2) by ring]
  exact (abs_add_le _ _).trans (by linarith only [h _ he,hh])

private theorem flat_log (hR : 1 ≤ R) (hu : R*|u| ≤ 1) (m : ℕ) :
    exp ((m:ℝ)*log (cos u)) = cos u^m ∧
    (m:ℝ)*log (cos u) ≤ -((m:ℝ)*u^2)/16 ∧
    |(m:ℝ)*log (cos u) + (m:ℝ)*u^2/2| ≤ 9*R^2*m*u^4 := by
  have hx := (le_mul_of_one_le_left (abs_nonneg _) hR).trans hu
  have hc := cos_half hx
  refine ⟨by rw [exp_nat_mul,exp_log (by linarith)],?_,?_⟩
  · linarith only [mul_le_mul_of_nonneg_left (log_gauss hx) (Nat.cast_nonneg (α:=ℝ) m)]
  rw [show (m:ℝ)*log (cos u)+m*u^2/2=(m:ℝ)*(log (cos u)+u^2/2) by ring,
    abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  linarith only [mul_le_mul_of_nonneg_left (log_approx hx) (Nat.cast_nonneg (α:=ℝ) m),
    mul_le_mul_of_nonneg_right (one_le_pow₀ hR (n:=2)) (show 0 ≤ (m:ℝ)*u^4 by positivity)]

private theorem exp_control {x y t r s : ℝ} (hr : 0 ≤ r)
    (ht : t ∈ Set.Icc (min x y) (max x y)) (hx : x ≤ -r/16) (hy : y ≤ -r/16)
    (hx' : |x+r/2| ≤ s) (hy' : |y+r/2| ≤ s) :
    exp t ≤ exp (-r/32) ∧ |exp t - exp (-r/2)| ≤ s * exp (-r/32) := by
  have hu := ht.2.trans (max_le hx hy)
  refine ⟨exp_le_exp.mpr (by linarith),?_⟩
  have hh : |t- -r/2| ≤ s := by
    rw [abs_le]
    obtain ⟨hl,hh⟩ := ht
    rcases le_total x y with h|h
    · rw [min_eq_left h] at hl
      rw [max_eq_right h] at hh
      constructor <;> linarith [(abs_le.mp hx').1,(abs_le.mp hy').2]
    rw [min_eq_right h] at hl
    rw [max_eq_left h] at hh
    constructor <;> linarith [(abs_le.mp hx').2,(abs_le.mp hy').1]
  obtain ⟨z,hz,he⟩ := exp_between t (-r/2)
  rw [he,abs_mul,abs_of_pos (exp_pos _)]
  exact mul_le_mul hh (exp_le_exp.mpr (hz.2.trans (max_le (by linarith) (by linarith))))
    (exp_pos _).le ((abs_nonneg _).trans hh)

theorem C_control (hR : 1 ≤ R) (hw : a.w ≤ (R-1)^2) :
    |a.C| ≤ 12*R^2*a.w := by
  exact (a.C_abs hw).trans (mul_le_mul_of_nonneg_right (by nlinarith) a.w_nn)

private theorem small_error (hR : 1 ≤ R) (hw : a.w ≤ (R-1)^2) (hu : R*|u| ≤ 1) :
    |cos u^m - a.P u - a.C*u^4/12*exp (-((m:ℝ)*u^2)/2)| ≤
      12*R^4*a.w*(u^6+(m:ℝ)*u^8)*exp (-((m:ℝ)*u^2)/32) := by
  obtain ⟨ha,hb,hc⟩ := a.central_log hR hw hu
  obtain ⟨hd,he,hf⟩ := flat_log hR hu m
  obtain ⟨t,ht,hg⟩ := exp_between ((m:ℝ)*log (cos u)) (a.L u)
  obtain ⟨hh,hi⟩ := exp_control (by positivity) ht he hb hf (a.log_gaussian_error hR hw hu)
  rw [hd,ha] at hg
  have hj : |a.C*u^4/12| ≤ R^2*a.w*u^4 := by
    rw [abs_div,abs_mul,abs_of_nonneg (show 0 ≤ u^4 by positivity),abs_of_pos (by norm_num : (0:ℝ)<12)]
    linarith only [mul_le_mul_of_nonneg_right (a.C_control hR hw) (show 0 ≤ u^4 by positivity)]
  have hw' := a.w_nn
  rw [show cos u^m-a.P u-a.C*u^4/12*exp (-((m:ℝ)*u^2)/2) =
    ((m:ℝ)*log (cos u)-a.L u-a.C*u^4/12)*exp t +
    a.C*u^4/12*(exp t - exp (-((m:ℝ)*u^2)/2)) by rw [hg];ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul (a.C*_/_),abs_of_pos (exp_pos t)]
  have h1 := mul_le_mul hc hh (exp_pos _).le (by positivity)
  have h2 := mul_le_mul hj hi (abs_nonneg _) (by positivity)
  linarith only [h1,h2,show 0 ≤ R^4*a.w*(m:ℝ)*u^8*exp (-((m:ℝ)*u^2)/32) by positivity]

theorem cos_power_bound {v : ℝ} (m : ℕ) (hv : |v| ≤ π/2) :
    |cos v^m| ≤ exp (-((m:ℝ)*v^2)/16) := by
  have h := cos_gaussian_shift hv 0
  simp only [add_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_div] at h
  rw [abs_pow,show -((m:ℝ)*v^2)/16 = (m:ℝ)*(-(v^2)/16) by ring,exp_nat_mul]
  exact pow_le_pow_left₀ (abs_nonneg _) h _

theorem signed_lobe {v : ℝ} (hm : 0 < m) (k : ℕ) (hv : |v| ≤ π/2) (hu : u = v + k*π) :
    |cos u^m - a.P u| ≤ (|v| * (|u|/2+4*u^2)+u^2/2)*a.w *
      exp (-((m:ℝ)-2)*v^2/16+u^2*a.w/2) := by
  have hw := a.w_nn
  have hl := a.lobe hm k hv hu
  rw [← mul_pow, ← cos_add_nat_mul_pi,← hu] at hl
  have hp := cf_small a.off u
  rw [a.w_off] at hp
  have hc := (cos_power_bound m hv).trans (exp_le_exp.mpr (show -((m:ℝ)*v^2)/16 ≤
      -((m:ℝ)-2)*v^2/16+u^2*a.w/2 by
        linarith only [sq_nonneg v,mul_nonneg (sq_nonneg u) hw]))
  have h : |cos u^m| = |cos v^m| := by
    rw [hu,cos_add_nat_mul_pi,abs_pow,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_pow]
  have hh := mul_le_mul (h.le.trans hc) hp (abs_nonneg _) (exp_pos _).le
  rw [← abs_mul,mul_sub,mul_one] at hh
  rw [abs_sub_comm] at hl
  exact (abs_sub_le _ (cos u^m*cf a.off u) _).trans (by linarith only [hh,hl])

theorem central_error (hR : 1 ≤ R) (hw : a.w ≤ (R-1)^2)
    (hm : 4 + 16*a.w ≤ (m:ℝ)) (hu : |u| ≤ π/2) :
    |cos u^m - a.P u - a.C*u^4/12*exp (-((m:ℝ)*u^2)/2)| ≤
      12*R^4*a.w*(u^6+(m:ℝ)*u^8)*exp (-((m:ℝ)*u^2)/32) := by
  by_cases h : R*|u| ≤ 1
  · exact a.small_error hR hw h
  have hw' := a.w_nn
  have hm' : 0 < m := by exact_mod_cast (show (0:ℝ) < m by linarith)
  have ha := a.signed_lobe hm' 0 hu (show u = u + (↑(0:ℕ):ℝ)*π by simp)
  have hb : |u| * (|u|/2+4*u^2)+u^2/2 ≤ 10*u^2 := by
    nlinarith only [sq_abs u, sq_nonneg u,
      mul_le_mul_of_nonneg_right (show |u| ≤ 2 by linarith [pi_lt_four]) (sq_nonneg u)]
  have hc : -((m:ℝ)-2)*u^2/16+u^2*a.w/2 ≤ -((m:ℝ)*u^2)/32 := by
    linarith only [mul_le_mul_of_nonneg_right hm (sq_nonneg u)]
  have hd := ha.trans (mul_le_mul (mul_le_mul_of_nonneg_right hb hw')
    (exp_le_exp.mpr hc) (exp_pos _).le (by positivity))
  have he : |a.C*u^4/12| ≤ R^2*a.w*u^4 := by
    rw [abs_div,abs_mul,abs_of_nonneg (show 0 ≤ u^4 by positivity),abs_of_pos (by norm_num : (0:ℝ)<12)]
    linarith only [mul_le_mul_of_nonneg_right (a.C_control hR hw) (show 0 ≤ u^4 by positivity)]
  have hf : 1 ≤ R^2*u^2 := by
    have hi := one_le_pow₀ (le_of_not_ge h) (n:=2)
    rwa [mul_pow,sq_abs] at hi
  have hg : 1 ≤ R^4*u^4 := by
    convert! one_le_pow₀ hf (n:=2) using 1
    ring
  refine (abs_sub _ _).trans ((add_le_add (d := R^2*a.w*u^4 * exp (-((m:ℝ)*u^2)/32))
    hd ?_).trans ?_)
  · rw [abs_mul,abs_of_pos (exp_pos _)]
    exact mul_le_mul he (exp_le_exp.mpr (by linarith [show 0 ≤ (m:ℝ)*u^2 by positivity]))
      (exp_pos _).le (by positivity)
  · rw [← add_mul]
    apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
    linarith only [mul_le_mul_of_nonneg_right hg (show 0 ≤ a.w*u^2 by positivity),
      mul_le_mul_of_nonneg_right hf (show 0 ≤ R^2*a.w*u^4 by positivity),
      show 0 ≤ R^4*a.w*u^6 by positivity,show 0 ≤ R^4*a.w*m*u^8 by positivity]
end Pattern
end EK.Transition

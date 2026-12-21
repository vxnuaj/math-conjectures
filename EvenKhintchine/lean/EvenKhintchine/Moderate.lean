import EvenKhintchine.Summation

noncomputable section
namespace EK.Transition
open Real MeasureTheory Set
variable {m k : ℕ} {p u : ℝ}

def lobeG (m k : ℕ) (x : ℝ) := exp (-((m:ℝ)*(x-center k)^2)/32)

theorem Gcell (hm : 0 < m) (k : ℕ) :
    cell m k (lobeG m k) ≤ √(π/(1/32)) := by
  rw [cell_zoom hm,integral_indicator (show MeasurableSet (window m) from measurableSet_Ioc)]
  simp only [lobeG,zoom,add_sub_cancel_right,sq_scale hm,
    show ∀ t : ℝ, -(t^2)/32=-(1/32)*t^2 by intro;ring]
  rw [← integral_gaussian]
  exact setIntegral_le_integral (integrable_exp_neg_mul_sq (by norm_num))
    (Filter.Eventually.of_forall fun _ => (exp_pos _).le)

def moderate := 10 * exp 1 * √(π/(1/32)) + 192

theorem wt_square (hp : 5/2 ≤ p) (hu : 1 ≤ u) :
    Minor.wt p u * u^2 ≤ u^(-3/2:ℝ) := by
  have hu' : 0 < u := by linarith
  rw [Minor.wt,← rpow_two,← rpow_add hu']
  exact rpow_le_rpow_of_exponent_le hu (by linarith)

namespace Pattern
variable (a : Pattern m)

def tailEnvelope (k : ℕ) (x : ℝ) :=
  10 * exp 1 * lobeG m k x + (|signed m x| + |a.P x|)

theorem tailEnvelope_nn (k : ℕ) (x : ℝ) : 0 ≤ a.tailEnvelope k x := by
  unfold tailEnvelope lobeG;positivity

theorem tailEnvelope_int (k : ℕ) : IntegrableOn (a.tailEnvelope k) (Transition.lobe k) := by
  have hx := a.P_cont
  have hy := signed_cont m
  apply (Continuous.integrableOn_Icc _).mono_set Ioc_subset_Icc_self
  unfold tailEnvelope lobeG;fun_prop

theorem tailEnvelope_cell (hm : 512*a.w+8 ≤ (m:ℝ)) (k : ℕ) :
    cell m k (a.tailEnvelope k) ≤ moderate := by
  have hm' : 0 < m := by exact_mod_cast (show (0:ℝ)<m by linarith [a.w_nn])
  have h1 := (packed_signed hm').block_int k
  have h2 := (packed_P a hm).block_int k
  have h3 : IntegrableOn (lobeG m k) (Transition.lobe k) :=
    (Continuous.integrableOn_Icc (by unfold lobeG;fun_prop)).mono_set Ioc_subset_Icc_self
  unfold cell tailEnvelope moderate
  rw [integral_add (h3.integrable.const_mul _) (h1.integrable.fun_add h2.integrable),
    integral_const_mul,integral_add h1 h2,mul_add,mul_add,mul_left_comm (√m)]
  exact add_le_add (mul_le_mul_of_nonneg_left (Gcell hm' k) (by positivity))
    ((add_le_add ((packed_signed hm').block k) ((packed_P a hm).block k)).trans (by norm_num))

theorem delta_envelope (hm : 4 ≤ m) (hu : u ∈ Transition.lobe k) :
    |a.delta u| ≤ u^2*a.w * a.tailEnvelope k u := by
  have hw := a.w_nn
  by_cases h : u^2*a.w ≤ 1
  · let v := u-center k
    have hv := (lobe_mem hu).2
    have ht := a.signed_lobe (by omega) (k+1) hv
      (show u=u-center k + ↑(k+1:ℕ)*π by unfold center;ring)
    have h1 := lobe_ge hu
    have h2 : |v| * (|u|/2+4*u^2)+u^2/2 ≤ 10*u^2 := by
      rw [abs_of_pos (by linarith : 0 < u)]
      have h3 : |v| ≤ 2 := hv.trans (by linarith [pi_lt_four])
      nlinarith [mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ u/2+4*u^2)]
    have hh : exp (-((m:ℝ)-2)*v^2/16+u^2*a.w/2) ≤ exp 1 * lobeG m k u := by
      rw [lobeG,← exp_add,exp_le_exp]
      change _ ≤ 1 + -((m:ℝ)*v^2)/32
      have hr : (4:ℝ) ≤ m := by exact_mod_cast hm
      linarith only [h,mul_le_mul_of_nonneg_right hr (sq_nonneg v)]
    refine ht.trans ((mul_le_mul (mul_le_mul_of_nonneg_right h2 hw) hh
      (exp_pos _).le (by positivity)).trans ?_)
    unfold tailEnvelope
    linarith only [mul_nonneg (mul_nonneg (sq_nonneg u) hw) (add_nonneg (abs_nonneg (signed m u))
      (abs_nonneg (a.P u)))]
  refine (abs_sub (signed m u) (a.P u)).trans (le_trans ?_
    (le_mul_of_one_le_left (a.tailEnvelope_nn _ _) (not_le.mp h).le))
  exact le_add_of_nonneg_left (by unfold lobeG;positivity)

theorem piece_relative (hm : 512*a.w+8 ≤ (m:ℝ)) (hp : 5/2 ≤ p) (k : ℕ) :
    |a.piece k p| ≤ a.w * seriesDom k * moderate := by
  have hm' : 4 ≤ m := by exact_mod_cast (show (4:ℝ) ≤ m by linarith [a.w_nn])
  refine (cell_dom _ _ (a.tailEnvelope_int k) ?_).trans
    (mul_le_mul_of_nonneg_left (a.tailEnvelope_cell hm k) (mul_nonneg a.w_nn (dom_nn _)))
  intro x hx
  have h1 := lobe_ge hx
  have h2 := (wt_range (by linarith : 2 ≤ p) h1).1
  rw [weigh,abs_mul,abs_of_nonneg h2]
  refine (mul_le_mul_of_nonneg_left (a.delta_envelope hm' hx) h2).trans ?_
  have h3 := (wt_square hp h1).trans (dom_le (lobe_mem hx).1)
  linarith only [mul_le_mul_of_nonneg_right h3 (mul_nonneg a.w_nn (a.tailEnvelope_nn k x))]
end Pattern
end EK.Transition

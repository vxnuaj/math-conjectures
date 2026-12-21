import EvenKhintchine.TailPower

noncomputable section
namespace EK.Transition
open Real MeasureTheory Set Finset
variable {m j : ℕ} {p : ℝ}

def allowance := 3000+3000*budget

theorem allowance_pos : 0 < allowance := by unfold allowance;linarith [budget_nn]

namespace Pattern
variable (a : Pattern m)

private theorem mean_outer (hp : 2 ≤ p) (hl : 0 < #a.good) (j : ℕ) :
    outer m j p a.P ≤ (↑(#a.good):ℝ)⁻¹ *
      ∑ i ∈ a.good, outer m j p (power (#a.good) (1+a.d i)) := by
  have hp' : 0 < p := by linarith
  have hi := weigh_int j hp' a.P_cont.abs.measurable
    (C:=1) (by intro x;rw [abs_abs];exact a.P_abs _)
  have hg : ∀ᵐ x ∂(volume.restrict (Ioi (edge j))), 0 ≤ Minor.wt p x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact rpow_nonneg (zero_le_one.trans ((edge_one _).trans hx.le)) _
  refine le_trans ?_ (a.mean_integral hg hl hi (fun i _ =>
    weigh_int j hp' (power_cont _ _).measurable (power_le _ _)))
  apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
  apply integral_mono_ae (weigh_int j hp' a.P_cont.measurable a.P_abs) hi
  filter_upwards [hg] with x hx
  exact mul_le_mul_of_nonneg_left (le_abs_self _) hx

theorem coarse (hm : 512*a.w + 8 ≤ (m:ℝ)) (hp : p ∈ Icc (2:ℝ) 3) (hj : j ≤ 1) :
    -(allowance*a.w/m) ≤ a.excess j p := by
  obtain ⟨h1,h2⟩ := a.many hm
  have hl : 0 < #a.good := by omega
  have h3 : #a.good ≤ m := by simpa using card_le_univ a.good
  let l := (#a.good:ℝ)
  have hl' : 0 < l := by unfold l;exact_mod_cast hl
  have hm' : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hlo : (m:ℝ) ≤ 2*l := by unfold l;exact_mod_cast h1
  have hhi : l ≤ (m:ℝ) := Nat.cast_le.mpr h3
  let B := outer m j p (power m 1)
  let E := (8*((m:ℝ)-l)/m)*budget
  have hB : |B| ≤ budget := (packed_power (by omega) (by omega) (by norm_num)).outer_le _ hp.1
  have h (i) (hi : i ∈ a.good) :
      outer m j p (power (#a.good) (1+a.d i)) ≤
      B + p*B*a.d i + (E + (1152+9*budget)*a.d i^2) := by
    have hh := outer_power_approx h2 h1 h3
      (show |1+a.d i-1| ≤ 1/16 by rw [add_sub_cancel_left];exact (a.good_mem i).mp hi) hp hj
    simp only [add_sub_cancel_left] at hh
    exact sub_le_iff_le_add'.mp (abs_le.mp hh).2
  have hs := sum_le_sum h
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,sum_const,
    nsmul_eq_mul, ← mul_sum,← mul_sum] at hs
  have ht := (a.mean_outer hp.1 hl j).trans (mul_le_mul_of_nonneg_left hs
    (inv_nonneg.mpr hl'.le))
  have hd : (∑ i ∈ a.good,a.d i^2) ≤ a.w :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)).trans a.w_d
  have hu : p*B*(∑ i ∈ a.good,a.d i) ≤ 51*budget*a.w := by
    have hh := mul_le_mul (mul_le_mul (show |p| ≤ 3 by
      rw [abs_of_pos (by linarith [hp.1] : 0 < p)];exact hp.2) hB (abs_nonneg _) (by norm_num)) a.omitted.2 (abs_nonneg _)
      (mul_nonneg (by norm_num) budget_nn)
    rw [← abs_mul,← abs_mul] at hh
    exact (le_abs_self _).trans (hh.trans_eq (by ring))
  have hv : E ≤ 2048*budget*a.w/m := by
    unfold E
    rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ hm'.le
    have h : (m:ℝ) - l ≤ 256*a.w := a.omitted.1
    linarith only [mul_le_mul_of_nonneg_right h budget_nn]
  have hb : 0 ≤ (1152+60*budget)*a.w := mul_nonneg (by linarith [budget_nn]) a.w_nn
  have hh : l⁻¹ * (l*B+p*B*(∑ i ∈ a.good,a.d i)+(l*E+(1152+9*budget)*∑ i ∈ a.good,a.d i^2))
      ≤ B + allowance*a.w/m := by
    rw [inv_mul_le_iff₀ hl',mul_add,mul_div_assoc']
    have hD := mul_le_mul_of_nonneg_left hd (by linarith [budget_nn] : 0 ≤ 1152+9*budget)
    have hE := mul_le_mul_of_nonneg_left hv hl'.le
    have hL : (1152+60*budget)*a.w ≤ l*(2304+120*budget)*a.w/m := by
      rw [le_div_iff₀ hm']
      linarith only [mul_le_mul_of_nonneg_right hlo hb]
    rw [mul_div_assoc'] at hE
    have hX : 0 ≤ l*(696+832*budget)*a.w/m :=
      div_nonneg (mul_nonneg (mul_nonneg hl'.le (by linarith [budget_nn])) a.w_nn) hm'.le
    unfold allowance
    simp only [div_eq_mul_inv] at hE hL hX ⊢
    linarith only [hu,hD,hE,hL,hX]
  change _ ≤ B - outer m j p a.P
  linarith only [ht.trans hh]
end Pattern
end EK.Transition

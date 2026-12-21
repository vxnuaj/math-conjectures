import SmallCaps.SaddleSide

noncomputable section
namespace SmallCaps.Tilt
open Real Finset MeasureTheory
variable {n : ℕ} {a : Vec n} {t v x b r z : ℝ}

variable {C : ℝ}
open Filter Topology

theorem pair_integral (ht : 0 < t) (hb : 0 < b) (hC : 1 ≤ C) (k : ℕ) :
    (∫ v in edge b k..edge b (k+1), wave C t b v) +
    (∫ v in -edge b (k+1)..-edge b k, wave C t b v) ≤
      (t*b)^2/π^2 * (reserve k-reserve (k+1)) * (expense C b * mass0) := by
  let z := ((k+1:ℕ):ℝ)*π/b
  let p := (t*b)^2/π^2 * (reserve k-reserve (k+1))
  have hp : 0 ≤ p := mul_nonneg (by positivity) (le_trans (by positivity) (half_sum k))
  have hv (v : ℝ) (h : v ∈ Set.Icc (-edge b 0) (edge b 0)) :
      wave C t b (v+z) + wave C t b (v-z) ≤ p * cell C b v := by
    rw [wave,wave,cell_shift hb C v (k+1),cell_unshift hb C v (k+1),← add_mul]
    unfold z
    push_cast
    exact mul_le_mul_of_nonneg_right (side_pair ht hb k h) (bell_pos _).le
  have hw := wave_cont ht C b
  have h := neg_le_self (edge_pos hb 0).le
  have h' : (∫ v in -edge b 0..edge b 0, wave C t b (v+z) + wave C t b (v-z)) ≤
      ∫ v in -edge b 0..edge b 0, p*cell C b v :=
    intervalIntegral.integral_mono_on h (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by unfold cell squeeze bell; fun_prop) _ _) hv
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_comp_add_right,intervalIntegral.integral_comp_sub_right,
    intervalIntegral.integral_const_mul] at h'
  have hl : -edge b 0 + z = edge b k := by unfold edge z; push_cast; ring
  have hu : edge b 0 + z = edge b (k+1) := by unfold edge z; push_cast; ring
  rw [hl,hu,show -edge b 0 - z = -edge b (k+1) by linarith only [hu],
    show edge b 0 - z = -edge b k by linarith only [hl]] at h'
  exact h'.trans (mul_le_mul_of_nonneg_left (unweighted_cell hb hC) hp)

theorem wave_integral_edges (ht : 0 < t) (hb : 0 < b) (hC : 1 ≤ C) (k : ℕ) :
    (∫ v in -edge b k..edge b k, wave C t b v) ≤ modMass t +
      ((1+(t*b)^2/π^2*(6-reserve k))*expense C b-1)*mass0 := by
  induction k with
  | zero =>
    simpa only [reserve,if_true,sub_self,mul_zero,add_zero,one_mul] using weighted_cell ht hb hC
  | succ k ih =>
    have hi (x y : ℝ) : IntervalIntegrable (wave C t b) volume x y :=
      (wave_cont ht _ _).intervalIntegrable _ _
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi _ (-edge b k)) (hi _ _),
      ← intervalIntegral.integral_add_adjacent_intervals (hi (-edge b k) (edge b k)) (hi _ _)]
    linarith only [ih,pair_integral ht hb hC k]

theorem wave_integral (ht : 0 < t) (hb : 0 < b) (hC : 1 ≤ C) :
    (∫ v, wave C t b v) ≤ modMass t + ((1+61/100*(t*b)^2)*expense C b-1)*mass0 := by
  apply le_of_tendsto (intervalIntegral_tendsto_integral (wave_int ht C b)
    (tendsto_neg_atTop_atBot (G := ℝ)) tendsto_id)
  filter_upwards [eventually_ge_atTop (0:ℝ)] with R hR
  obtain ⟨k,hk⟩ := exists_nat_gt (R*b/π)
  have he : R ≤ edge b k := by
    unfold edge
    rw [le_div_iff₀ hb]
    linarith only [(div_lt_iff₀ pi_pos).mp hk,pi_pos]
  have h := intervalIntegral.integral_mono_interval (μ := volume) (neg_le_neg he) (neg_le_self hR) he
    (Eventually.of_forall (wave_nonneg C t b)) ((wave_cont ht C b).intervalIntegrable _ _)
  apply (h.trans (wave_integral_edges ht hb hC k)).trans
  have hc : 0 < C := by linarith only [hC]
  have hm := mass0_pos
  have hh : 0 < expense C b := by unfold expense; positivity
  have hπ : 6/π^2 ≤ 61/100 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [pi_gt_d2]
  have hl : (t*b)^2/π^2*(6-reserve k) ≤ 61/100*(t*b)^2 := by
    apply le_trans (mul_le_mul_of_nonneg_left (sub_le_self _ (reserve_nonneg k))
      (by positivity : 0 ≤ (t*b)^2/π^2))
    rw [show (t*b)^2/π^2*6 = 6/π^2*(t*b)^2 by ring]
    exact mul_le_mul_of_nonneg_right hπ (sq_nonneg _)
  gcongr

theorem wave_trivial (ht : 0 < t) (C b : ℝ) :
    (∫ v, wave C t b v) ≤ 63/50*t*mass0 := by
  have h := integral_mono (wave_int ht C b) (weight_integrable ht)
    (fun _ => mul_le_of_le_one_right (norm_nonneg _) (bell_le _))
  rw [weight_integral ht] at h
  have hp : 5/2 ≤ mass0 := by
    apply le_of_sq_le_sq _ mass0_pos.le
    rw [mass0_sq]
    linarith only [pi_gt_d2]
  linarith only [h,mul_le_mul_of_nonneg_left hp ht.le,
    mul_lt_mul_of_pos_left pi_lt_d2 ht]

theorem wave_amount (ht : 24/5 ≤ t) (hb : 0 < b) (hz : (t*b)^2 ≤ 5/3) :
    (∫ v, wave (cosh (t*b)) t b v) ≤ modMass t + (amount ((t*b)^2)-1)*mass0 := by
  have ht' : 0 < t := by linarith only [ht]
  apply (wave_integral ht' hb (one_le_cosh _)).trans
  have hc := cosh_pos (t*b)
  have hm := mass0_pos
  have h₀ : b^2 ≤ (t*b)^2/23 := by
    rw [mul_pow,le_div_iff₀ (by norm_num),mul_comm]
    exact mul_le_mul_of_nonneg_right (floor_sq ht) (sq_nonneg _)
  have h₁ : expense (cosh (t*b)) b ≤
      (1+3/5*(t*b)^2)*(1+2/23*(t*b)^2*(1+3/5*(t*b)^2)^2) := by
    apply le_trans (b := (1+3/5*(t*b)^2)+2*((t*b)^2/23)*(1+3/5*(t*b)^2)^3)
    · unfold expense
      have he := cosh_rational hz
      gcongr
    exact le_of_eq (by ring)
  rw [amount,mul_assoc (1+61/100*(t*b)^2)]
  gcongr

theorem compensated_wave (ht : 24/5 ≤ t) (hb : 0 < b) :
    exp (-debt t b) * (∫ v, wave (cosh (t*b)) t b v) ≤
      modMass t - 11/50 * tanh (t*b)^2 * mass0 := by
  have ht' : 0 < t := by linarith only [ht]
  have hm := mass0_pos
  have h₁ := modMass_lower ht
  have hc : tanh (t*b)^2 ≤ min ((t*b)^2) 1 :=
    le_min (tanh_le_square _) (tanh_sq_lt_one _).le
  rw [exp_neg,inv_mul_le_iff₀ (exp_pos _)]
  rcases le_total ((t*b)^2) (5/3) with hz|hz
  · apply (wave_amount ht hb hz).trans
    have h := credit_budget (sq_nonneg _) hz
    have he : 0 ≤ 19/20-11/50*min ((t*b)^2) 1 := by
      linarith only [min_le_right ((t*b)^2) (1:ℝ)]
    have h₂ := mul_le_mul_of_nonneg_right
      (h.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (quote_le ht hb)) he)) hm.le
    have h₃ := mul_nonneg (sub_nonneg.mpr (one_le_exp_iff.mpr (debt_nonneg t b))) (sub_nonneg.mpr h₁)
    linarith only [h₂,h₃,mul_le_mul_of_nonneg_left hc (mul_nonneg hm.le (exp_pos (debt t b)).le)]
  apply (wave_trivial ht' _ _).trans
  have h := mul_le_mul_of_nonneg_right (high_debt ht hb hz) hm.le
  apply h.trans
  rw [mul_comm (19/20-11/50 : ℝ),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  linarith only [h₁,mul_le_mul_of_nonneg_right (tanh_sq_lt_one (t*b)).le hm.le]

end SmallCaps.Tilt

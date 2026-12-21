import SmallCaps.SwitchLimits

noncomputable section
namespace SmallCaps.Switch
open Real Finset Filter Topology MeasureTheory
variable {ι : Type*} {f : Filter ι} {m : ι → ℕ} {x y t : ι → ℝ}

def density (k : ℕ) (z : ℝ) := 4*u (k+2)*φ z

theorem density_pos (k : ℕ) (z : ℝ) : 0 < density k z :=
  mul_pos (mul_pos (by norm_num) (u_pos (by omega))) (φ_pos _)

theorem density_limit (ho : ∀ᶠ i in f, Odd (m i)) (ht : Tendsto t f atTop) :
    Tendsto (fun i => R (m i) (t i)/density (m i) (t i)) f (𝓝 1) := by
  have he := (tendsto_const_nhds (x := (1:ℝ))).div
    ((tendsto_const_nhds (x := (1:ℝ))).sub (mesh_limit.comp ht)) (by norm_num)
  rw [sub_zero,div_one] at he
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
  · filter_upwards [ho,ht.eventually (eventually_gt_atTop 0)] with i hi hp
    exact (one_le_div (density_pos _ _)).mpr (central_R hi hp).1
  filter_upwards [ho,ht.eventually (eventually_gt_atTop 0)] with i hi hp
  rw [div_le_iff₀ (density_pos _ _),mul_comm]
  simp only [Function.comp_def,Pi.div_apply,mul_one_div]
  exact (central_R hi hp).2

theorem premium_scale (ho : ∀ᶠ i in f, Odd (m i)) (ht : Tendsto t f atTop) :
    Tendsto (fun i => (t i)^2*gain (m i) (t i)/density (m i) (t i)) f (𝓝 1) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (fraction_one (square_infty ht) 3) (density_limit ho ht)
  · filter_upwards [ho,ht.eventually (eventually_gt_atTop 0)] with i hi hp
    rw [le_div_iff₀ (density_pos _ _),div_mul_eq_mul_div,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (gain_squeeze hi hp).1 (sq_nonneg _)
  filter_upwards [ho,ht.eventually (eventually_gt_atTop 0)] with i hi hp
  apply div_le_div_of_nonneg_right _ (density_pos _ _).le
  have hh := (le_div_iff₀ (by positivity)).mp (gain_squeeze hi hp).2
  linarith only [hh,gain_pos hi hp.le]

theorem loss_scale (ho : ∀ᶠ i in f, Odd (m i)) (ht : Tendsto t f atTop) :
    Tendsto (fun i => t i*loss (m i) (t i)/density (m i) (t i)) f (𝓝 1) := by
  have he := (density_limit ho ht).sub ((premium_scale ho ht).div_atTop (square_infty ht))
  rw [sub_zero] at he
  apply he.congr'
  filter_upwards [ht.eventually (eventually_gt_atTop 0)] with i hp
  unfold gain loss
  have := density_pos (m i) (t i)
  field_simp
  ring

theorem ratio_scale (ho : ∀ᶠ i in f, Odd (m i)) (ht : Tendsto t f atTop) :
    Tendsto (fun i => t i*(R (m i) (t i)/loss (m i) (t i)-t i)) f (𝓝 1) := by
  have he := (premium_scale ho ht).div (loss_scale ho ht) one_ne_zero
  rw [div_one] at he
  apply he.congr'
  filter_upwards [ho,ht.eventually (eventually_gt_atTop 0)] with i hi hp
  simp only [Pi.div_apply,show ∀ k z, gain k z = R k z-z*loss k z from fun _ _ => rfl]
  have := density_pos (m i) (t i)
  have := loss_pos hi (t i)
  field_simp

theorem ratio_sq_scale (ho : ∀ᶠ i in f, Odd (m i)) (ht : Tendsto t f atTop) :
    Tendsto (fun i => (R (m i) (t i)/loss (m i) (t i))^2-(t i)^2) f (𝓝 2) := by
  have ha := ratio_scale ho ht
  have he := (ha.const_mul 2).add ((ha.div_atTop ht).pow 2)
  norm_num at he
  apply he.congr'
  filter_upwards [ht.eventually (eventually_gt_atTop 0)] with i hp
  rw [mul_div_cancel_left₀ _ hp.ne']
  ring

end SmallCaps.Switch


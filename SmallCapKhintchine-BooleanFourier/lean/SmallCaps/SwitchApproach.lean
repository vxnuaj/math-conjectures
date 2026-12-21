import SmallCaps.SwitchSecond

noncomputable section
namespace SmallCaps.Switch
open Real Finset Filter Topology MeasureTheory
variable {ι : Type*} {f : Filter ι} {m : ι → ℕ} {x y t : ι → ℝ}

theorem Track.x_infty (h : Track f m x y) : Tendsto x f atTop :=
  tendsto_atTop_mono' f (h.roots.mono fun _ hi => hi.before.le) h.y_infty

theorem Track.gap (h : Track f m x y) :
    Tendsto (fun i => (↑(m i+2:ℕ):ℝ) - (x i)^2) f (𝓝 0) := by
  have ht : Tendsto (fun i => ((m i:ℝ)+1)/2) f atTop := by
    apply Tendsto.atTop_div_const (by norm_num)
    exact tendsto_atTop_mono (fun _ => (lt_add_one _).le) h.grow
  have he := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp ht).const_mul 32
  rw [mul_zero] at he
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
  · filter_upwards [h.roots] with i hi
    exact sub_nonneg.mpr ((lt_sqrt hi.positive.le).mp hi.right).le
  filter_upwards [h.roots,h.top.eventually (eventually_ge_atTop 15)] with i hi hm
  apply (hi.K_close hm).trans
  simp only [Function.comp_def,neg_div]
  push_cast
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  nlinarith [Nat.cast_nonneg (m i) (α := ℝ)]

theorem Track.phi_ratio (h : Track f m x y) :
    Tendsto (fun i => φ (x i)/φ (√(↑(m i+2:ℕ):ℝ))) f (𝓝 1) := by
  have he := (h.gap.div_const 2).rexp
  rw [zero_div,exp_zero] at he
  apply he.congr'
  filter_upwards with i
  rw [φ,φ,sq_sqrt (by positivity),div_div_div_cancel_right₀ (by positivity),← exp_sub]
  congr 1
  ring

theorem Track.count (h : Track f m x y) :
    Tendsto (fun i => (↑(m i+2:ℕ):ℝ)/(x i)^2) f (𝓝 1) := by
  have he := (h.gap.div_atTop (square_infty h.x_infty)).add
    (tendsto_const_nhds (x := (1:ℝ)))
  rw [zero_add] at he
  apply he.congr'
  filter_upwards [h.roots] with i hi
  have := hi.positive
  field_simp
  ring

theorem Track.normalize (h : Track f m x y) :
    Tendsto (fun i => ((m i:ℝ)+1)/(x i)^2) f (𝓝 1) := by
  have he := h.count.sub ((tendsto_const_nhds (x := (1:ℝ))).div_atTop
    (square_infty h.x_infty))
  rw [sub_zero] at he
  apply he.congr'
  filter_upwards with i
  push_cast
  ring

theorem Track.den_scale (h : Track f m x y) :
    Tendsto (fun i => den (m i) (x i)/(x i)^2) f (𝓝 1) := by
  have he := ((((tendsto_const_nhds (x := (1:ℝ))).div_atTop
    (square_infty h.x_infty)).pow 2).add (h.step.mul h.normalize)).sqrt
  norm_num at he
  apply he.congr'
  filter_upwards [h.roots] with i hi
  have := hi.positive
  rw [← sqrt_sq (show 0 ≤ den (m i) (x i)/(x i)^2 by have := den_pos (m i) (x i); positivity),
    div_pow,den_sq]
  congr 1
  field_simp

end SmallCaps.Switch


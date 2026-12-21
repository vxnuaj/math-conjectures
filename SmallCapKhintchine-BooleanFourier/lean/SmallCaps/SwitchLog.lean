import SmallCaps.SwitchLeading

noncomputable section
namespace SmallCaps.Switch
open Real Finset Filter Topology MeasureTheory
variable {ι : Type*} {f : Filter ι} {m : ι → ℕ} {x y t : ι → ℝ}

theorem log_law {w z : ℝ} (hw : 0 < w) (hz : 0 < z) :
    2*log (8*w*φ z/z) = 2*log w - z^2 - 2*log z + log (16/π)+log 2 := by
  have he : 2*log 8 - log (2*π) = log (16/π) + log 2 := by
    rw [← show log ((8:ℝ)^2) = 2*log 8 by rw [log_pow]; norm_num,
      ← log_div (by positivity) (by positivity),← log_mul (by positivity) (by positivity)]
    congr 1
    ring
  have hφ := φ_pos z
  rw [log_div (by positivity) hz.ne',log_mul (by positivity) hφ.ne',
    log_mul (by norm_num) hw.ne',φ,log_div (by positivity) (by positivity),
    log_exp,log_sqrt (by positivity)]
  linarith only [he]

theorem log_small (ht : Tendsto t f atTop) :
    Tendsto (fun i => log (t i)/(t i)^2) f (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds ((tendsto_const_nhds (x := (1:ℝ))).div_atTop ht)
  · filter_upwards [ht.eventually (eventually_ge_atTop 1)] with i hi
    exact div_nonneg (log_nonneg hi) (sq_nonneg _)
  filter_upwards [ht.eventually (eventually_gt_atTop 0)] with i hi
  rw [sq,← div_div]
  apply div_le_div_of_nonneg_right _ hi.le
  exact (div_le_one hi).mpr (by linarith only [log_le_sub_one_of_pos hi])

theorem Track.log_scale (h : Track f m x y) :
    Tendsto (fun i => 2*log (m i)/(y i)^2) f (𝓝 1) := by
  have he := (h.gaussian.log one_ne_zero).const_mul 2
  have ha := ((he.sub (tendsto_const_nhds (x := log (16/π)))).sub
    (tendsto_const_nhds (x := log 2))).div_atTop (square_infty h.y_infty)
  have hh := ((tendsto_const_nhds (x := (1:ℝ))).add
    ((log_small h.y_infty).const_mul 2)).add ha
  norm_num at hh
  apply hh.congr'
  filter_upwards [h.roots] with i hi
  have hp := hi.pos
  have hm : 0 < (m i:ℝ) := Nat.cast_pos.mpr hi.odd.pos
  rw [log_law hm hp]
  field_simp
  ring

theorem Track.F_log (h : Track f m x y) :
    Tendsto (fun i => (y i)^2-2*log (m i)+log (log (m i))) f (𝓝 (log (16/π))) := by
  have he := ((tendsto_const_nhds (x := log (16/π))).add
    (h.log_scale.log one_ne_zero)).sub ((h.gaussian.log one_ne_zero).const_mul 2)
  rw [log_one,add_zero,mul_zero,sub_zero] at he
  apply he.congr'
  filter_upwards [h.roots,h.grow.eventually (eventually_gt_atTop 1)] with i hi hm
  have hp := hi.pos
  have hl := log_pos hm
  rw [log_law (by linarith : 0 < (m i:ℝ)) hp,
    log_div (y := (y i)^2) (by positivity) (by positivity),log_mul (by norm_num) hl.ne',log_pow]
  push_cast
  ring

end SmallCaps.Switch


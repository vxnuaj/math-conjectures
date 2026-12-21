import SmallCaps.SwitchShift

noncomputable section
namespace SmallCaps.Switch
open Real Finset Filter Topology MeasureTheory
variable {ι : Type*} {f : Filter ι} {m : ι → ℕ} {x y t : ι → ℝ}

theorem Track.error_small (h : Track f m x y) :
    Tendsto (fun i => (relative (m i) (y i)-1)*slopeCost (m i) (y i)) f (𝓝 0) := by
  have he := ((h.aScale.mul (h.leading.pow 2)).mul h.cost_sq).div_const 4
  rw [mul_zero,zero_div] at he
  apply he.congr'
  filter_upwards [h.roots] with i hi
  have hm : 0 < (m i:ℝ) := Nat.cast_pos.mpr hi.odd.pos
  rw [show (m i:ℝ)^2*aStar (m i)*(relative (m i) (y i))^2*
      ((slopeCost (m i) (y i))^2/m i)/4 =
      ((m i:ℝ)^2*aStar (m i)*(relative (m i) (y i))^2*slopeCost (m i) (y i))*
      slopeCost (m i) (y i)/(4*m i) by ring,← shift_eq hi]
  field_simp

theorem Track.weight_small (h : Track f m x y) :
    Tendsto (fun i => ((m i:ℝ)^2*aStar (m i)-1)*slopeCost (m i) (y i)) f (𝓝 0) := by
  have he := (((h.step.add (tendsto_const_nhds (x := (1:ℝ)))).mul h.step).neg).mul h.cost_small
  rw [mul_zero] at he
  apply he.congr'
  filter_upwards [h.roots] with i hi
  have := hi.odd.pos
  unfold aStar
  field_simp
  ring

theorem Track.F_shift (h : Track f m x y) :
    Tendsto (fun i => 4*m i*(relative (m i) (y i)-1)-(y i)^2) f (𝓝 2) := by
  have he := (((h.aScale.mul (h.leading.add (tendsto_const_nhds (x := (1:ℝ))))).mul
    h.error_small).add h.weight_small).add h.cost_shift
  rw [mul_zero,add_zero,zero_add] at he
  apply he.congr'
  filter_upwards [h.roots] with i hi
  rw [shift_eq hi]
  ring

/-- Constant-order expansion in the Boolean switching deficit. -/
theorem Track.F_correction (h : Track f m x y) :
    Tendsto (fun i => 4*m i*(relative (m i) (y i)-1)-2*log (m i)+log (log (m i)))
      f (𝓝 (2+log (16/π))) := by
  exact (h.F_shift.add h.F_log).congr' (Eventually.of_forall fun _ => by ring)

end SmallCaps.Switch


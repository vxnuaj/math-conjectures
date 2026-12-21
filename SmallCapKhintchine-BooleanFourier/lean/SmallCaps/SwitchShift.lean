import SmallCaps.SwitchLog

noncomputable section
namespace SmallCaps.Switch
open Real Finset Filter Topology MeasureTheory
variable {ι : Type*} {f : Filter ι} {m : ι → ℕ} {x y t : ι → ℝ}

def slopeCost (k : ℕ) (z : ℝ) := (R k z/loss k z)^2 + 1/k

theorem shift_eq {k : ℕ} {a b : ℝ} (h : Roots k a b) :
    4*k*(relative k b - 1) = (k:ℝ)^2*aStar k*(relative k b)^2*slopeCost k b := by
  have h0 := h.odd.pos
  have h1 := u_pos h.odd.pos
  have h2 := loss_pos h.odd b
  have h3 := aStar_pos k
  have he := h.loss_id
  unfold relative slopeCost
  field_simp at he ⊢
  linarith only [he]

theorem Track.y_fourth (h : Track f m x y) :
    Tendsto (fun i => y i^4/(m i:ℝ)) f (𝓝 0) := by
  have he := ((((phi_decay 2).comp h.y_infty).div_atTop h.y_infty).const_mul 8).div
    h.gaussian one_ne_zero
  rw [mul_zero,zero_div] at he
  apply he.congr'
  filter_upwards [h.roots] with i hi
  have := hi.pos
  have := φ_pos (y i)
  simp only [Pi.div_apply,Function.comp_def]
  field_simp

theorem Track.cost_shift (h : Track f m x y) :
    Tendsto (fun i => slopeCost (m i) (y i)-(y i)^2) f (𝓝 2) := by
  have he := (ratio_sq_scale h.odd h.y_infty).add
    ((tendsto_const_nhds (x := (1:ℝ))).div_atTop h.grow)
  rw [add_zero] at he
  exact he.congr' (Eventually.of_forall fun _ => by unfold slopeCost; ring)

theorem Track.cost_rel (h : Track f m x y) :
    Tendsto (fun i => slopeCost (m i) (y i)/(y i)^2) f (𝓝 1) := by
  have he := (h.cost_shift.div_atTop (square_infty h.y_infty)).add
    (tendsto_const_nhds (x := (1:ℝ)))
  rw [zero_add] at he
  apply he.congr'
  filter_upwards [h.roots] with i hi
  have := hi.pos
  field_simp
  ring

theorem Track.cost_sq (h : Track f m x y) :
    Tendsto (fun i => (slopeCost (m i) (y i))^2/m i) f (𝓝 0) := by
  have he := (h.cost_rel.pow 2).mul h.y_fourth
  rw [mul_zero] at he
  apply he.congr'
  filter_upwards [h.roots] with i hi
  have := hi.pos
  field_simp

theorem Track.cost_small (h : Track f m x y) :
    Tendsto (fun i => slopeCost (m i) (y i)/m i) f (𝓝 0) := by
  have he := h.cost_sq.div_atTop (square_infty h.y_infty)
  have hh := he.div h.cost_rel one_ne_zero
  rw [zero_div] at hh
  apply hh.congr'
  filter_upwards [h.roots] with i hi
  have hh : 0 < slopeCost (m i) (y i) := by
    have := hi.odd.pos
    unfold slopeCost
    positivity
  have := hi.pos
  simp only [Pi.div_apply]
  field_simp

end SmallCaps.Switch


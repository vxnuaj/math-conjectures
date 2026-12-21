import SmallCaps.SwitchScale

noncomputable section
namespace SmallCaps.Switch
open Real Finset Filter Topology MeasureTheory
variable {ι : Type*} {f : Filter ι} {m : ι → ℕ} {x y t : ι → ℝ}

def relative (k : ℕ) (z : ℝ) := 2*loss k z/(k*u k*aStar k)

theorem Track.odd (h : Track f m x y) : ∀ᶠ i in f, Odd (m i) :=
  h.roots.mono fun _ hi => hi.odd

theorem Track.leading (h : Track f m x y) :
    Tendsto (fun i => relative (m i) (y i)) f (𝓝 1) := by
  have he := ((tendsto_const_nhds (x := (2:ℝ))).sub
    (factor_limit.comp h.y_infty)).sub h.a_limit
  rw [sub_zero,sub_zero] at he
  have hg := (tendsto_const_nhds (x := (2:ℝ))).div he (by norm_num)
  rw [div_self (by norm_num : (2:ℝ) ≠ 0)] at hg
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg
  · filter_upwards [h.roots] with i hi
    have := hi.odd.pos
    have := u_pos hi.odd.pos
    have := aStar_pos (m i)
    rw [relative,one_le_div (by positivity)]
    linarith only [hi.loss_lower]
  filter_upwards [h.roots,h.top.eventually (eventually_ge_atTop 15),
    he.eventually (lt_mem_nhds (by norm_num : (0:ℝ) < 2))] with i hi hm hp
  have := hi.odd.pos
  have := u_pos hi.odd.pos
  have := aStar_pos (m i)
  simp only [Pi.div_apply,Function.comp_def] at hp ⊢
  rw [relative,div_le_div_iff₀ (by positivity) hp]
  linarith only [hi.loss_bound hm le_rfl]

theorem Track.gaussian (h : Track f m x y) :
    Tendsto (fun i => 8*(m i:ℝ)*φ (y i)/y i) f (𝓝 1) := by
  have he := (h.leading.mul h.aScale).div
    (h.step.mul (loss_scale h.odd h.y_infty)) (by norm_num)
  norm_num at he
  apply he.congr'
  filter_upwards [h.roots] with i hi
  have h0 := hi.odd.pos
  have h1 := u_pos hi.odd.pos
  have h2 := u_pos (show 0 < m i+2 by omega)
  have h3 := loss_pos hi.odd (y i)
  have h4 := φ_pos (y i)
  have h5 := aStar_pos (m i)
  have h6 := hi.pos
  simp only [Pi.div_apply,relative,density]
  field_simp
  linarith only [u_step hi.odd]

end SmallCaps.Switch


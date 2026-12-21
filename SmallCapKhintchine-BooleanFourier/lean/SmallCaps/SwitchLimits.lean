import SmallCaps.SwitchExcess

noncomputable section
namespace SmallCaps.Switch
open Real Finset Filter Topology MeasureTheory
variable {ι : Type*} {f : Filter ι} {m : ι → ℕ} {x y t : ι → ℝ}

theorem phi_decay (k : ℕ) : Tendsto (fun z => z^(2*k)*φ z) atTop (𝓝 0) := by
  have he := (tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp
    ((tendsto_pow_atTop (show (2:ℕ) ≠ 0 by decide) (α := ℝ)).atTop_div_const
      (by norm_num : (0:ℝ)<2))
  have hh := (he.const_mul (2^k)).div_const (√(2*π))
  rw [mul_zero,zero_div] at hh
  apply hh.congr'
  filter_upwards with z
  simp only [Function.comp_def,φ,neg_div,div_pow,pow_mul]
  field_simp

theorem mesh_limit : Tendsto mesh atTop (𝓝 0) := by
  have he := tendsto_exp_neg_atTop_nhds_zero.comp
    ((tendsto_pow_atTop (show (2:ℕ) ≠ 0 by decide) (α := ℝ)).const_mul_atTop
      (by norm_num : (0:ℝ)<4))
  unfold mesh
  simpa only [Function.comp_def,neg_mul] using he

theorem factor_limit : Tendsto factor atTop (𝓝 0) := by
  have hh := (phi_decay 1).const_mul 9
  rw [mul_zero] at hh
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with z hz
    have := φ_pos z
    unfold factor
    have : 0 < z := by linarith
    positivity
  filter_upwards [eventually_ge_atTop (1:ℝ)] with z hz
  have hd : 1/z ≤ 1 := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1) hz |>.trans (by norm_num)
  rw [← mul_assoc]
  unfold factor
  apply mul_le_mul_of_nonneg_right _ (φ_pos _).le
  norm_num at hd ⊢
  nlinarith

theorem square_infty (ht : Tendsto t f atTop) : Tendsto (fun i => (t i)^2) f atTop :=
  (tendsto_pow_atTop (show (2:ℕ) ≠ 0 by decide) (α := ℝ)).comp ht

theorem fraction_one (ht : Tendsto t f atTop) (c : ℝ) :
    Tendsto (fun i => t i/(t i+c)) f (𝓝 1) := by
  have he := (tendsto_const_nhds (x := (1:ℝ))).div
    ((tendsto_const_nhds (x := (1:ℝ))).add
      ((tendsto_const_nhds (x := c)).div_atTop ht)) (by norm_num)
  rw [add_zero,div_one] at he
  apply he.congr'
  filter_upwards [ht.eventually (eventually_gt_atTop (0:ℝ))] with i hi
  simp only [Pi.div_apply]
  field_simp

structure Track (f : Filter ι) (m : ι → ℕ) (x y : ι → ℝ) : Prop where
  top : Tendsto m f atTop
  roots : ∀ᶠ i in f, Roots (m i) (x i) (y i)

theorem Track.grow (h : Track f m x y) : Tendsto (fun i => (m i : ℝ)) f atTop :=
  tendsto_natCast_atTop_atTop.comp h.top

theorem Track.step (h : Track f m x y) :
    Tendsto (fun i => (m i : ℝ)/(m i+1)) f (𝓝 1) := fraction_one h.grow 1

theorem Track.aScale (h : Track f m x y) :
    Tendsto (fun i => (m i : ℝ)^2*aStar (m i)) f (𝓝 1) := by
  have he := h.step.pow 2
  rw [one_pow] at he
  exact he.congr' (Eventually.of_forall (fun i => by simp only [aStar,div_pow]; ring))

theorem Track.a_limit (h : Track f m x y) :
    Tendsto (fun i => aStar (m i)) f (𝓝 0) := by
  apply (h.aScale.div_atTop (square_infty h.grow)).congr'
  filter_upwards [h.grow.eventually (eventually_gt_atTop (0:ℝ))] with i hi
  field_simp

theorem Track.y_infty (h : Track f m x y) : Tendsto y f atTop := by
  refine tendsto_atTop.2 (fun b => ?_)
  have hp : 0 < 7/4*(1-response b) := mul_pos (by norm_num) (sub_pos.mpr (response_lt _))
  have ht := (tendsto_const_nhds (x := (1:ℝ))).div_atTop h.grow
  filter_upwards [h.roots,h.top.eventually (eventually_ge_atTop 15),
    ht.eventually (gt_mem_nhds hp)] with i hi hm he
  by_contra! hy
  have hh := central_lower hi.odd hm (sub_le_sub_left (response_increasing.monotone hy.le) 1)
    (sub_nonneg.mpr (response_lt _).le)
  have hu := u_pos hi.odd.pos
  linarith only [hh,hi.loss_half hm,
    mul_lt_mul_of_pos_right ((aStar_upper hi.odd.pos).trans he) hu]

end SmallCaps.Switch


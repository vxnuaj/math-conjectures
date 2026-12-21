import SmallCaps.GridFreq

noncomputable section
namespace SmallCaps.Grid
open Real Finset Filter Topology MeasureTheory
variable {n k j m l : ℕ} {x y z t a b r h s u v B c : ℝ} {o : Bool} {f g : ℝ → ℝ} {A d e w : Vec n} {i : Fin n} {p : Fin n → ℤ}
variable {β : Fin n → ℕ} {S T : Finset (Fin n)}

def band (k : ℕ) := Set.Ioo (0:ℝ) (π/2*√(k:ℝ))
def cut (k : ℕ) (f : ℝ → ℝ) := (band k).indicator (fun s => f (s/√(k:ℝ)))
def half := (Set.Ioi (0:ℝ)).indicator Tilt.bell
def costheta (β : Fin n → ℕ) (w : Vec n) (u s : ℝ) :=
  cut (size β) (wave β w u) s-half s*cubeCos w u
def domin (u s : ℝ) := (exp (u^2/2)+1)*exp (-(1/32)*s^2)

theorem cut_eq (hk : 0 < k) (f : ℝ → ℝ) :
    2/π*(∫ s, cut k f s) = √(k:ℝ)*avg f := by
  rw [cut,band,integral_indicator measurableSet_Ioo,← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by positivity : (0:ℝ) ≤ π/2*√(k:ℝ)),
    intervalIntegral.integral_comp_div f (by positivity),zero_div,
    mul_div_cancel_right₀ _ (by positivity),smul_eq_mul,avg,mul_left_comm]

theorem half_int : Integrable half :=
  Tilt.bell_integrable.indicator measurableSet_Ioi

theorem half_eq : 2/π*(∫ s, half s) = c₀ := by
  rw [half,integral_indicator measurableSet_Ioi,Tilt.bell_eq,integral_gaussian_Ioi]
  have hp := c_bounds.2.2
  apply (sq_eq_sq₀ (by positivity) hp.le).mp
  rw [c₀,mul_pow,div_pow,div_pow,sq_sqrt (by positivity),sq_sqrt (by positivity)]
  field_simp

theorem domin_int (u : ℝ) : Integrable (domin u) :=
  (integrable_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1/32)).const_mul _

theorem cut_meas (β : Fin n → ℕ) (w : Vec n) (u : ℝ) :
    AEStronglyMeasurable (cut (size β) (wave β w u)) volume := by
  have hc : Continuous (fun s => wave β w u (s/√(size β:ℝ))) :=
    (QI.shifted_cont _ _).comp (continuous_id.div_const _)
  exact hc.aestronglyMeasurable.indicator measurableSet_Ioo

theorem cut_bound (hk : 0 < size β) (hu : theta β ≤ 1) (hw : normSq w ≤ 1)
    (u s : ℝ) :
    |cut (size β) (wave β w u) s| ≤ exp (u^2/2)*exp (-(1/32)*s^2) := by
  unfold cut
  by_cases hs : s ∈ band (size β)
  · rw [Set.indicator_of_mem hs]
    apply wave_decay hk hu hw
    exact ⟨div_pos hs.1 (by positivity),(div_lt_iff₀ (by positivity)).mpr hs.2⟩
  rw [Set.indicator_of_notMem hs,abs_zero]
  positivity

theorem costheta_bound (hk : 0 < size β) (hu : theta β ≤ 1) (hw : normSq w ≤ 1)
    (u s : ℝ) : ‖costheta β w u s‖ ≤ domin u s := by
  rw [Real.norm_eq_abs,costheta,domin,add_mul,one_mul]
  apply (abs_sub _ _).trans
  apply add_le_add (cut_bound hk hu hw u s)
  rw [abs_mul]
  apply (mul_le_of_le_one_right (abs_nonneg _) (cf_le _ _)).trans
  unfold half
  by_cases hs : s ∈ Set.Ioi (0:ℝ)
  · rw [Set.indicator_of_mem hs,abs_of_pos (Tilt.bell_pos _),Tilt.bell,exp_le_exp]
    linarith only [sq_nonneg s]
  rw [Set.indicator_of_notMem hs,abs_zero]
  exact (exp_pos _).le

variable {ι : Type*} {F : Filter ι} {N : ι → ℕ}
    {bq : (i : ι) → Fin (N i) → ℕ} {W : (i : ι) → Vec (N i)}

theorem rate_lim (h : Tendsto N F atTop) (s u : ℝ) :
    Tendsto (fun i => rate (2*s^4/N i) s u) F (𝓝 0) := by
  have hb : Tendsto (fun i => 2*s^4/(N i:ℝ)) F (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp h)
  have hc : Continuous (fun x => rate x s u) := by unfold rate; fun_prop
  have he := (hc.tendsto 0).comp hb
  rw [show rate 0 s u=0 by simp [rate]] at he
  exact he


structure Chain (bq : (i : ι) → Fin (N i) → ℕ) (W : (i : ι) → Vec (N i))
    (F : Filter ι) : Prop where
  grow : Tendsto (fun i => size (bq i)) F atTop
  load : ∀ᶠ i in F, theta (bq i) ≤ 1
  unit : ∀ᶠ i in F, normSq (W i) ≤ 1
  ortho : ∀ᶠ i in F, QI.orth (coeffs (bq i)) (W i)

theorem Chain.pos (Hc : Chain bq W F) : ∀ᶠ i in F, 0 < size (bq i) :=
  Hc.grow.eventually (eventually_gt_atTop 0)

theorem Chain.limit (Hc : Chain bq W F) (u s : ℝ) :
    Tendsto (fun i => costheta (bq i) (W i) u s) F (𝓝 0) := by
  by_cases hs : 0 < s
  · have hu : Tendsto (fun i => π/2*√(size (bq i):ℝ)) F atTop :=
      (tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp
        Hc.grow)).const_mul_atTop (by positivity)
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ (rate_lim Hc.grow s u)
    filter_upwards [Hc.pos,Hc.load,Hc.unit,Hc.ortho,hu.eventually (eventually_gt_atTop s)]
      with i hi hl hw ho hx
    rw [Real.norm_eq_abs,costheta,cut,half,Set.indicator_of_mem
      (show s ∈ band (size (bq i)) from ⟨hs,hx⟩),Set.indicator_of_mem (Set.mem_Ioi.mpr hs)]
    exact wave_bound hi hl ho hw s u
  apply tendsto_const_nhds.congr'
  filter_upwards with i
  rw [costheta,cut,half,Set.indicator_of_notMem
    (show s ∉ band (size (bq i)) from fun h => hs h.1),
    Set.indicator_of_notMem (show s ∉ Set.Ioi (0:ℝ) from hs),zero_mul,sub_zero]

theorem wave_int (hk : 0 < size β) (hu : theta β ≤ 1) (hw : normSq w ≤ 1)
    (u : ℝ) : Integrable (cut (size β) (wave β w u)) := by
  refine Integrable.mono' ((integrable_exp_neg_mul_sq
    (by norm_num : (0:ℝ) < 1/32)).const_mul (exp (u^2/2))) (cut_meas _ _ _) ?_
  exact Eventually.of_forall fun s => by rw [Real.norm_eq_abs]; exact cut_bound hk hu hw _ _

theorem Chain.wave_lim [F.IsCountablyGenerated] (Hc : Chain bq W F) (u : ℝ) :
    Tendsto (fun i => √(size (bq i):ℝ)*avg (wave (bq i) (W i) u)-c₀*cubeCos (W i) u)
      F (𝓝 0) := by
  have h := tendsto_integral_filter_of_dominated_convergence (μ := volume)
    (F := fun i => costheta (bq i) (W i) u) (f := fun _ => (0:ℝ)) (l := F) (domin u)
    (Eventually.of_forall fun i => (cut_meas _ _ _).sub
      (half_int.mul_const _).aestronglyMeasurable)
    (by
      filter_upwards [Hc.pos,Hc.load,Hc.unit] with i hi hu hw
      exact Eventually.of_forall fun s => costheta_bound hi hu hw _ s)
    (domin_int u) (Eventually.of_forall (Hc.limit u))
  have ht := h.const_mul (2/π)
  rw [integral_zero,mul_zero] at ht
  apply ht.congr'
  filter_upwards [Hc.pos,Hc.load,Hc.unit] with i hi hu hw
  rw [show costheta (bq i) (W i) u =
    fun s => cut _ (wave (bq i) (W i) u) s-half s*cubeCos (W i) u by rfl,
    integral_sub (wave_int hi hu hw u) (half_int.mul_const _),mul_sub,cut_eq hi,
    integral_mul_const,← mul_assoc,half_eq]

end SmallCaps.Grid


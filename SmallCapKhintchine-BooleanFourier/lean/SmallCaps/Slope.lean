import SmallCaps.Cube

noncomputable section
namespace SmallCaps
open Finset Filter MeasureTheory Real Topology
variable {m : ℕ}

theorem walk_eq (x : Cube m) : walk x = block univ (fun _ => 1) x := by
  simp [walk, block, sg]

theorem walk_pos (ho : Odd m) (x : Cube m) : 0 < |walk x| := by
  rw [walk_eq]
  exact lt_of_lt_of_le zero_lt_one (block_gap (by simpa) _ _)

theorem walk_mean (ho : Odd m) : E (fun x : Cube m => |walk x|) = m * u m := by
  have e := block_correlation (s := univ) (fun _ : Fin m => 1) (by simp) ho
  simp only [← walk_eq, lin, one_mul, walk, sg_mul] at e
  simpa [walk,mass] using e

theorem φ_pos (z : ℝ) : 0 < φ z := by unfold φ; positivity

theorem φ_continuous : Continuous φ := by
  unfold φ
  apply Continuous.div_const
  apply Continuous.rexp
  exact ((continuous_id.pow 2).neg).div_const 2

theorem response_continuous : Continuous response :=
  continuous_const.mul (intervalIntegral.continuous_primitive
    (fun a b => φ_continuous.intervalIntegrable a b) 0)

theorem response_increasing : StrictMono response := by
  intro a b hab
  have h := intervalIntegral.integral_pos hab φ_continuous.continuousOn
    (fun x _ => (φ_pos x).le) ⟨a,⟨le_rfl,hab.le⟩,φ_pos a⟩
  have he := intervalIntegral.integral_add_adjacent_intervals
    (φ_continuous.intervalIntegrable (μ := volume) 0 a) (φ_continuous.intervalIntegrable a b)
  unfold response
  linarith only [h,he]

theorem response_limit : Tendsto response atTop (𝓝 1) := by
  have hφ : φ = fun x => exp (-(1/2:ℝ)*x^2) / √(2*π) := by
    funext x
    unfold φ
    rw [show -(x^2)/2 = -(1/2:ℝ)*x^2 by ring]
  have hi : Integrable φ := by
    rw [hφ]
    exact (integrable_exp_neg_mul_sq (by norm_num : (0:ℝ)<1/2)).div_const _
  have he : (∫ x in Set.Ioi (0:ℝ), φ x) = 1/2 := by
    rw [hφ, integral_div, integral_gaussian_Ioi, show π / (1/2) = 2*π by ring]
    have hp : 0 < √(2*π) := by positivity
    field_simp
  have h := intervalIntegral_tendsto_integral_Ioi 0 hi.integrableOn
    (tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop)
  rw [he] at h
  unfold response
  simpa only [id, show (2:ℝ)*(1/2)=1 by norm_num] using h.const_mul 2

theorem corr_continuous (m : ℕ) : Continuous (corr m) := by
  unfold corr E
  apply Continuous.div_const
  apply continuous_finsetSum
  intro x _
  exact continuous_const.mul (response_continuous.comp (continuous_id.mul continuous_const))

theorem corr_increasing (ho : Odd m) : StrictMono (corr m) := by
  intro a b h
  unfold corr E
  apply div_lt_div_of_pos_right _ (by positivity)
  apply sum_lt_sum_of_nonempty univ_nonempty
  intro x _
  exact mul_lt_mul_of_pos_left (response_increasing
    (mul_lt_mul_of_pos_right h (walk_pos ho x))) (walk_pos ho x)

theorem corr_limit (ho : Odd m) : Tendsto (corr m) atTop (𝓝 (m * u m)) := by
  rw [← walk_mean ho]
  unfold corr E
  apply Tendsto.div_const
  apply tendsto_finsetSum
  intro x _
  have h := response_limit.comp (tendsto_id.atTop_mul_const (walk_pos ho x))
  simpa only [mul_one, Function.comp_def, id] using h.const_mul |walk x|

theorem corr_zero (m : ℕ) : corr m 0 = 0 := by simp [corr, response, E]

theorem invert_corr (ho : Odd m) {A : ℝ} (hp : 0 < A) (ha : A < m * u m) :
    ∃! x : ℝ, 0 < x ∧ corr m x = A := by
  obtain ⟨b,hb,hb'⟩ := ((eventually_ge_atTop (0:ℝ)).and
    ((corr_limit ho).eventually_const_lt ha)).exists
  have hc := intermediate_value_Icc hb (corr_continuous m).continuousOn
  obtain ⟨x,hx,he⟩ := hc (show A ∈ Set.Icc (corr m 0) (corr m b)
    from ⟨by rw [corr_zero]; exact hp.le, hb'.le⟩)
  refine ⟨x, ⟨?_,he⟩, fun y hy => (corr_increasing ho).injective (hy.2.trans he.symm)⟩
  exact lt_of_le_of_ne hx.1 fun e => hp.ne (by rw [← he, ← e, corr_zero])

theorem solve_slope (ho : Odd m) {θ : ℝ} (hθ : 0 < θ) (hu : θ < u m) :
    ∃! t, slope m θ t := by
  have hp := ho.pos
  exact invert_corr ho (mul_pos (by positivity) hθ) (mul_lt_mul_of_pos_left hu (by positivity))

end SmallCaps

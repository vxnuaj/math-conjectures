import SmallCaps.GrahamLimit

noncomputable section
namespace SmallCaps.GV
open Real Finset MeasureTheory Filter Topology
variable {x y t v u α b : ℝ} {n : ℕ}

def mode (α y : ℝ) (j : ℕ) (v : ℝ) :=
  exp (-α*j)*(2*((π-v)*cos (2*(y-j)*v)) - α*(sin (2*(y-j)*v)-sin (2*y*v)))

def target (α y : ℝ) := if 0 ≤ y then exp (-α*y) else 0

theorem sine_mode (y : ℝ) :
    (∫ v in (0:ℝ)..π, sin (2*y*v)) = numerator y / y := by
  by_cases h : y = 0
  · simp [h]
  rw [intervalIntegral.integral_comp_mul_left sin (mul_ne_zero two_ne_zero h),
    integral_sin,mul_zero,cos_zero,show 2*y*π=2*π*y by ring,smul_eq_mul,numerator]
  ring

theorem tent_mode (y : ℝ) :
    (∫ v in (0:ℝ)..π, (π-v)*cos (2*y*v)) =
      (if y = 0 then π^2/2 else numerator y/(2*y^2)) := by
  by_cases h : y = 0
  · simp only [h,if_true,mul_zero,zero_mul,cos_zero,mul_one]
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      (continuous_id'.intervalIntegrable _ _),intervalIntegral.integral_const,integral_id]
    simp
    ring
  rw [if_neg h,tent_general (mul_ne_zero two_ne_zero h),show 2*y*π=2*π*y by ring,numerator]
  ring

theorem mode_int (α y : ℝ) (j : ℕ) :
    (∫ v in (0:ℝ)..π, mode α y j v) =
      (if y = j then π^2*exp (-α*y) else numerator y*packet α y j) := by
  unfold mode
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _),sine_mode,sine_mode,tent_mode,
    numerator_sub]
  by_cases h : y = j
  · have hh : numerator y = 0 := by rw [← numerator_sub y j,h,sub_self]; simp [numerator]
    rw [hh,h,sub_self,if_pos rfl,if_pos rfl]
    ring
  rw [if_neg h,if_neg (sub_ne_zero.mpr h),packet,div_mul_eq_div_div]
  ring

theorem numerator_nat (n : ℕ) : numerator n = 0 := by
  rw [← numerator_sub n n,sub_self]
  simp [numerator]

theorem numerator_grid (hy : 0 ≤ y) (h : numerator y = 0) : ∃ n : ℕ, y = n := by
  obtain ⟨k,hk⟩ := (cos_eq_one_iff (2*π*y)).mp
    (by unfold numerator at h; linarith only [h])
  have he : y = k := by
    apply mul_left_cancel₀ (show 2*π ≠ 0 by positivity)
    linarith only [hk]
  have hp : 0 ≤ k := by exact_mod_cast (show (0:ℝ) ≤ k by linarith only [he,hy])
  exact ⟨k.toNat,by rw [he,← Int.cast_natCast,Int.toNat_of_nonneg hp]⟩

def levelSum (α y : ℝ) (n : ℕ) := ∑ j ∈ range n, ∫ v in (0:ℝ)..π, mode α y j v

theorem sum_nat (α : ℝ) (k n : ℕ) (h : k < n) : levelSum α k n = π^2*exp (-α*k) := by
  unfold levelSum
  simp_rw [mode_int,numerator_nat,zero_mul,Nat.cast_inj]
  simp [h]

theorem sum_else (h : ∀ k : ℕ, y ≠ k) (α : ℝ) (n : ℕ) :
    levelSum α y n = numerator y * (∑ j ∈ range n, packet α y j) := by
  unfold levelSum
  simp only [mode_int,if_neg (h _),mul_sum]

theorem majorant (h : 0 < α) (hu : Tendsto (levelSum α y) atTop (𝓝 u)) :
    π^2 * target α y ≤ u ∧ (numerator y = 0 → π^2 * target α y = u) := by
  rcases lt_or_ge y 0 with hy|hy
  · have he (k : ℕ) : y ≠ k := by linarith only [hy,Nat.cast_nonneg (α := ℝ) k]
    rw [target,if_neg hy.not_ge,mul_zero]
    constructor
    · apply ge_of_tendsto hu
      refine Eventually.of_forall fun n => ?_
      rw [sum_else he]
      exact mul_nonneg (numerator_nonneg y) (negative_packets hy _ _)
    intro h₀
    apply tendsto_nhds_unique _ hu
    apply tendsto_const_nhds.congr'
    exact Eventually.of_forall fun n => by rw [sum_else he,h₀,zero_mul]
  rw [target,if_pos hy]
  by_cases h₀ : numerator y = 0
  · obtain ⟨k,rfl⟩ := numerator_grid hy h₀
    have he : π^2 * exp (-α*k) = u := by
      apply tendsto_nhds_unique _ hu
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_gt_atTop k] with n hn
      exact (sum_nat α k n hn).symm
    exact ⟨he.le,fun _ => he⟩
  have hp : 0 < y := lt_of_le_of_ne hy (fun he => h₀ (by simp [← he,numerator]))
  have he (k : ℕ) : y ≠ k := fun hk => off_grid h₀ k (sub_eq_zero.mpr hk)
  exact ⟨packet_limit hp h₀ h (hu.congr' (Eventually.of_forall (sum_else he α))),
    fun h₁ => (h₀ h₁).elim⟩

end SmallCaps.GV


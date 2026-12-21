import SmallCaps.TailMass

noncomputable section
namespace SmallCaps.GV
open Real Finset MeasureTheory Filter Topology
variable {x y t v u α b : ℝ} {n : ℕ}
open SmallCaps.Tilt
open Complex (I)
variable {h : ℝ} {a : Vec n}

def gain (strict : Bool) (a : Vec n) (t : ℝ) :=
  t^2 * (tailProb strict a t / gaussTail t - 1)

theorem gain_le (H : Band a t h) (hw : spacing t h ≤ 60) (hb : tailConst ≤ t) :
    t^2 * (rat a t-1) + (spacing t h-6)^2/24 ≤ 3+12*t⁻¹^2 := by
  have ht := H.tpos
  have hu := near_upper H hw
  unfold optimum at hu
  have he : tailConst*t⁻¹^5 ≤ t⁻¹^4 := by
    apply (mul_le_mul_of_nonneg_right hb (show 0 ≤ t⁻¹^5 by positivity)).trans_eq
    field_simp
  have hh := hu.trans (add_le_add (le_refl _) he)
  field_simp at hh ⊢
  linarith only [hh]

theorem inverse_finite (ha : normSq a = 1) (ht : initial t) (hb : tailConst ≤ t)
    (strict : Bool) (hc : gaussTail t ≤ upperTail a t) :
    gain strict a t + (t^6*fourth a-36)^2/300000 ≤ 3+50012*t⁻¹^2 := by
  obtain ⟨h,H,hw⟩ := challenger ha ht hc
  have he : gain strict a t ≤ t^2*(rat a t-1) :=
    mul_le_mul_of_nonneg_left (sub_le_sub
      (div_le_div_of_nonneg_right (tail_sandwich strict a t).2 (tail_pos t).le) (le_refl 1)) (sq_nonneg t)
  linarith only [he,gain_le H hw hb,mass_square H hw]

theorem gain_positive (strict : Bool) (hc : 0 < gain strict a t) :
    gaussTail t ≤ upperTail a t := by
  have hm := pos_of_mul_pos_right hc (sq_nonneg t)
  exact ((one_lt_div (tail_pos t)).mp (sub_pos.mp hm)).le.trans (tail_sandwich strict a t).2

theorem mass_tendsto {N : ℕ → ℕ} (a : (i : ℕ) → Vec (N i)) (t : ℕ → ℝ) (strict : Bool)
    (ha : ∀ i, normSq (a i) = 1) (ht : Tendsto t atTop atTop)
    (hc : Tendsto (fun i => gain strict (a i) (t i)) atTop (𝓝 3)) :
    Tendsto (fun i => (t i)^6 * fourth (a i)) atTop (𝓝 36) := by
  have he : Tendsto (fun i => 300000 * (3+50012*(t i)⁻¹^2 - gain strict (a i) (t i)))
      atTop (𝓝 0) := by
    have hp : Tendsto (fun i => (t i)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp ht
    simpa only [zero_pow (by decide : 2 ≠ (0:ℕ)),mul_zero,add_zero,sub_self] using
      (((((hp.pow 2).const_mul 50012).const_add 3).sub hc).const_mul 300000)
  have hm : Tendsto (fun i => ((t i)^6 * fourth (a i) - 36)^2) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun _ => sq_nonneg _) _ he
    filter_upwards [ht.eventually (eventually_ge_atTop 1000),ht.eventually (eventually_ge_atTop budget),
      ht.eventually (eventually_ge_atTop tailConst),hc.eventually_const_lt (by norm_num : (0:ℝ) < 3)]
      with i hi hj hk hl
    linarith only [inverse_finite (ha i) ⟨hi,hj⟩ hk strict (gain_positive strict hl)]
  rw [tendsto_iff_dist_tendsto_zero]
  simpa only [Real.dist_eq,sqrt_sq_eq_abs,sqrt_zero] using hm.sqrt

theorem dimension_lower {N : ℕ → ℕ} (a : (i : ℕ) → Vec (N i)) (t : ℕ → ℝ) (strict : Bool)
    (ha : ∀ i, normSq (a i) = 1) (ht : Tendsto t atTop atTop)
    (hc : Tendsto (fun i => gain strict (a i) (t i)) atTop (𝓝 3))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, (t i)^6/(36+ε) ≤ N i := by
  have he := mass_tendsto a t strict ha ht hc
  filter_upwards [he.eventually_lt_const (show 36 < 36+ε by linarith)] with i hi
  rw [div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hi.le (Nat.cast_nonneg (α := ℝ) (N i)),
    mul_le_mul_of_nonneg_left (fourth_size (ha i)) (show 0 ≤ (t i)^6 by positivity)]

end SmallCaps.GV


import SmallCaps.GridAtom

noncomputable section
namespace SmallCaps.Grid
open Real Finset Filter Topology MeasureTheory
variable {n k j m l : ℕ} {x y z t a b r h s u v B c : ℝ} {o : Bool} {f g : ℝ → ℝ} {A d e w : Vec n} {i : Fin n} {p : Fin n → ℤ}
variable {β : Fin n → ℕ} {S T : Finset (Fin n)}
open Asymptotics

variable {ι : Type*} {F : Filter ι} {N : ι → ℕ}
    {bq : (i : ι) → Fin (N i) → ℕ} {W : (i : ι) → Vec (N i)}
variable {aₙ rₙ tₙ yₙ zₙ : ι → ℝ} {D : (i : ι) → Vec (N i)}

/-! Relative estimates that include zero residuals. -/
theorem minor (ht : Tendsto tₙ F (𝓝 0))
    (he : ∀ᶠ i in F, |yₙ i| ≤ tₙ i*zₙ i) :
    yₙ =o[F] zₙ := by
  refine IsLittleO.of_bound ?_
  intro c hc
  filter_upwards [he,ht.abs.eventually_le_const (show |(0:ℝ)| < c by rwa [abs_zero])]
    with i hi hu
  rw [Real.norm_eq_abs,Real.norm_eq_abs]
  apply hi.trans
  apply (le_abs_self _).trans
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right hu (abs_nonneg _)

theorem small_bound (h : yₙ =o[F] zₙ) (hz : ∀ᶠ i in F, 0 ≤ zₙ i) (ha : 0 < a) :
    ∀ᶠ i in F, |yₙ i| ≤ a*zₙ i := by
  filter_upwards [h.def ha,hz] with i hi hi'
  rwa [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hi'] at hi

theorem ratio_lim (ht : Tendsto N F atTop) (a : ℝ) :
    Tendsto (fun i => (N i:ℝ)/(N i+a)) F (𝓝 1) := by
  have h : Tendsto (fun i => a/(N i:ℝ)) F (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp ht)
  have he := (h.const_add 1).inv₀ (by norm_num)
  rw [add_zero,inv_one] at he
  apply he.congr'
  filter_upwards [ht.eventually (eventually_gt_atTop 0)] with i hi
  rw [show 1+a/(N i:ℝ) = (N i+a)/(N i:ℝ) by field_simp,inv_div]

theorem flat_err (hk : 0 < k) (hp : QI.parity o k) :
    |massUnit k-c₀*(1-QI.sign o*(1/(k:ℝ))/4)| ≤ 12*(1/(k:ℝ))^2 := by
  have ht : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hs : (1/√(k:ℝ))^2=1/k := by rw [div_pow,one_pow,sq_sqrt (by positivity)]
  have h := QI.walk_linear hp (show 0 < 1/√(k:ℝ) by positivity)
    (one_div_le_one_div_of_le (by norm_num) (one_le_sqrt.mpr ht) |>.trans (by norm_num))
    (by rw [hs,one_div,inv_mul_cancel₀ (by positivity)])
  rw [QI.mean_ones hp,show 4=2*2 by rfl,pow_mul,hs,one_div,inv_mul_eq_div] at h
  exact h

theorem flat_lim (ht : Tendsto N F atTop) (hp : ∀ᶠ i in F, QI.parity o (N i)) :
    Tendsto (fun i => massUnit (N i)) F (𝓝 c₀) := by
  have h : Tendsto (fun i => 1/(N i:ℝ)) F (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp ht)
  have h1 : Tendsto (fun i => massUnit (N i)-c₀*(1-QI.sign o*(1/(N i:ℝ))/4))
      F (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hh := (h.pow 2).const_mul 12
    rw [zero_pow (by decide : 2 ≠ 0),mul_zero] at hh
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hh
    filter_upwards [ht.eventually (eventually_gt_atTop 0),hp] with i hi hpar
    rw [Real.norm_eq_abs]
    exact flat_err hi hpar
  have he := h1.add ((((h.const_mul (QI.sign o)).div_const 4).const_sub 1).const_mul c₀)
  simpa only [mul_zero,zero_div,sub_zero,mul_one,zero_add,sub_add_cancel] using he

theorem gain_lim (ht : Tendsto N F atTop) (hp : ∀ᶠ i in F, QI.parity o (N i)) :
    Tendsto (fun i => unitGain o (N i)) F (𝓝 c₀) := by
  have hh := ((flat_lim ht hp).mul (ratio_lim ht (rise o))).mul (ratio_lim ht ((rise o:ℝ)+2))
  rw [mul_one,mul_one] at hh
  apply hh.congr'
  filter_upwards [ht.eventually (eventually_gt_atTop 0),hp] with i hi hpar
  rw [unitGain,grain_eq hi hpar,← add_assoc (N i:ℝ)]
  ring


def scale (o : Bool) (β : Fin n → ℕ) (a : ℝ) := theta β+QI.power o a

theorem scale_low (o : Bool) (β : Fin n → ℕ) (ha : 0 ≤ a) :
    theta β ≤ scale o β a := le_add_of_nonneg_right (QI.power_nn o ha)

theorem scale_nn (o : Bool) (β : Fin n → ℕ) (ha : 0 ≤ a) :
    0 ≤ scale o β a := (theta_nn _).trans (scale_low o β ha)

theorem scale_dev (o : Bool) (β : Fin n → ℕ) (a : ℝ) :
    QI.power o a ≤ scale o β a := le_add_of_nonneg_left (theta_nn _)

theorem scale_sq (o : Bool) (β : Fin n → ℕ) (ha : 0 ≤ a) (hu : a ≤ 1) :
    a^2 ≤ scale o β a := by
  apply le_trans _ (scale_dev o β a)
  cases o
  · exact sq_le ha hu
  exact le_rfl

structure Regime (o : Bool) (bq : (i : ι) → Fin (N i) → ℕ) (aₙ : ι → ℝ)
    (W : (i : ι) → Vec (N i)) (F : Filter ι) : Prop extends Chain bq W F where
  parity : ∀ᶠ i in F, phaseParity o (lift (bq i))
  light : Tendsto (fun i => theta (bq i)) F (𝓝 0)
  small : Tendsto aₙ F (𝓝 0)
  nn : ∀ᶠ i in F, 0 ≤ aₙ i
  length : ∀ᶠ i in F, aₙ i = 0 ∨ normSq (W i)=1

theorem Regime.par (Hr : Regime o bq aₙ W F) :
    ∀ᶠ i in F, QI.parity o (size (bq i)) := Hr.parity.mono fun _ h => size_parity h

theorem Regime.top (Hr : Regime o bq aₙ W F) :
    Tendsto (fun i => (size (bq i):ℝ)) F atTop :=
  tendsto_natCast_atTop_atTop.comp Hr.grow

theorem Regime.tiny (Hr : Regime o bq aₙ W F) :
    Tendsto (fun i => scale o (bq i) (aₙ i)) F (𝓝 0) := by
  have h : Tendsto (fun i => QI.power o (aₙ i)) F (𝓝 0) := by
    cases o
    · exact Hr.small
    simpa only [QI.power,if_true,zero_pow (by decide : 2 ≠ 0)] using Hr.small.pow 2
  simpa only [scale,zero_add] using Hr.light.add h

theorem Regime.nonneg (Hr : Regime o bq aₙ W F) :
    ∀ᶠ i in F, 0 ≤ scale o (bq i) (aₙ i) := Hr.nn.mono fun _ h => scale_nn _ _ h

end SmallCaps.Grid


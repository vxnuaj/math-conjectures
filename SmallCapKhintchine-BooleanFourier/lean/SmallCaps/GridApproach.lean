import SmallCaps.GridProject

noncomputable section
namespace SmallCaps.Grid
open Real Finset Filter Topology MeasureTheory
variable {n k j m l : ℕ} {x y z t a b r h s u v B c : ℝ} {o : Bool} {f g : ℝ → ℝ} {A d e w : Vec n} {i : Fin n} {p : Fin n → ℤ}
variable {β : Fin n → ℕ} {S T : Finset (Fin n)}
open Asymptotics

variable {ι : Type*} {F : Filter ι} {N : ι → ℕ}
    {bq : (i : ι) → Fin (N i) → ℕ} {W : (i : ι) → Vec (N i)}
variable {aₙ rₙ tₙ yₙ zₙ : ι → ℝ} {D : (i : ι) → Vec (N i)}
variable {P P' : (i : ι) → Fin (N i) → ℤ} {bq' : (i : ι) → Fin (N i) → ℕ}

structure Approach (o : Bool) (D : (i : ι) → Vec (N i)) (rₙ : ι → ℝ)
    (P : (i : ι) → Fin (N i) → ℤ) (F : Filter ι) : Prop where
  normed : ∀ᶠ i in F, normSq (D i)=1
  low : Tendsto (fun i => fourth (D i)) F (𝓝 0)
  pos : ∀ᶠ i in F, 0 < rₙ i
  parity : ∀ᶠ i in F, phaseParity o (P i)
  close : Tendsto (fun i => phaseCost o (D i) (rₙ i) (P i)) F (𝓝 0)

theorem cost_nn (o : Bool) (A : Vec n) (r : ℝ) (p : Fin n → ℤ) :
    0 ≤ phaseCost o A r p := (abs_nonneg _).trans (QI.phase_nonneg _ _ _ _)

theorem error_nn (A : Vec n) (r : ℝ) (p : Fin n → ℤ) :
    0 ≤ phaseErrorSq A r p := by unfold phaseErrorSq; positivity

theorem error_cost (o : Bool) (A : Vec n) (r : ℝ) (p : Fin n → ℤ) :
    QI.power o (√(phaseErrorSq A r p)) ≤ phaseCost o A r p := by
  rw [QI.power,phaseCost,sq_sqrt (error_nn _ _ _)]
  exact le_add_of_nonneg_left (abs_nonneg _)

theorem Approach.mass (Ha : Approach o D rₙ P F) :
    Tendsto (fun i => fourth (D i)/rₙ i^2) F (𝓝 1) := by
  rw [tendsto_iff_dist_tendsto_zero]
  simp only [Real.dist_eq]
  exact squeeze_zero (fun _ => abs_nonneg _) (fun _ => QI.phase_nonneg _ _ _ _) Ha.close

theorem Approach.err (Ha : Approach o D rₙ P F) :
    Tendsto (fun i => phaseErrorSq (D i) (rₙ i) (P i)) F (𝓝 0) := by
  have h := (QI.power_zero (f := fun i => √(phaseErrorSq (D i) (rₙ i) (P i)))
    o (fun _ => sqrt_nonneg _)).mp (squeeze_zero (fun _ => QI.power_nn _ (sqrt_nonneg _))
    (fun _ => error_cost _ _ _ _) Ha.close)
  simpa only [sq_sqrt (error_nn _ _ _),zero_pow (by decide : 2 ≠ 0)] using h.pow 2

theorem Approach.spacing (Ha : Approach o D rₙ P F) : Tendsto rₙ F (𝓝 0) := by
  have hh := (Ha.low.div Ha.mass one_ne_zero).sqrt
  rw [zero_div,sqrt_zero] at hh
  apply hh.congr'
  filter_upwards [Ha.pos,Ha.normed] with i hi hn
  have hq := fourth_pos hn
  rw [Pi.div_apply,div_div_eq_mul_div,mul_div_cancel_left₀ _ hq.ne',sqrt_sq hi.le]

theorem Approach.recover (Ha : Approach o D rₙ P F) :
    ∀ᶠ i in F, lift (natural (P i))=P i := by
  filter_upwards [Ha.pos,Ha.err.eventually_lt_const zero_lt_one] with i hr he
  exact natural_eq hr he

theorem Approach.nat (Ha : Approach o D rₙ P F) :
    Approach o D rₙ (fun i => lift (natural (P i))) F :=
  ⟨Ha.normed,Ha.low,Ha.pos,
    (Ha.parity.and Ha.recover).mono fun _ h => by rw [h.2]; exact h.1,
    Ha.close.congr' (Ha.recover.mono fun _ h => by dsimp only; rw [h])⟩

theorem Approach.positive (Ha : Approach o D rₙ (fun i => lift (bq i)) F) :
    ∀ᶠ i in F, 0 < Grid.size (bq i) := by
  filter_upwards [Ha.normed,Ha.pos,Ha.err.eventually_lt_const zero_lt_one,
    Ha.spacing.eventually_le_const zero_lt_one] with i hn hr he hu
  exact size_pos hn hr he hu

theorem Approach.project (Ha : Approach o D rₙ (fun i => lift (bq i)) F) :
    Tendsto (fun i => projection (D i) (bq i)/rₙ i) F (𝓝 1) := by
  rw [tendsto_iff_dist_tendsto_zero]
  simp only [Real.dist_eq]
  have he := Ha.err.sqrt
  rw [sqrt_zero] at he
  apply squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) _ he
  filter_upwards [Ha.positive,Ha.pos] with i hk hr
  apply le_sqrt_of_sq_le
  rw [sq_abs,fit_error hk hr]
  have hp : (1:ℝ) ≤ size (bq i) := by exact_mod_cast hk
  exact (le_mul_of_one_le_left (sq_nonneg _) hp).trans (le_add_of_nonneg_right (sq_nonneg _))

theorem Approach.len (Ha : Approach o D rₙ (fun i => lift (bq i)) F) :
    Tendsto (fun i => length (D i) (bq i)/rₙ i) F (𝓝 0) := by
  have he := Ha.err.sqrt
  rw [sqrt_zero] at he
  apply squeeze_zero' (Ha.pos.mono fun _ h => div_nonneg (length_nn _ _) h.le) _ he
  filter_upwards [Ha.positive,Ha.pos] with i hk hr
  apply le_sqrt_of_sq_le
  rw [fit_error hk hr]
  exact le_add_of_nonneg_left (by positivity)


theorem Approach.proj_pos (Ha : Approach o D rₙ (fun i => lift (bq i)) F) :
    ∀ᶠ i in F, 0 < projection (D i) (bq i) := by
  filter_upwards [Ha.pos,Ha.project.eventually_const_lt zero_lt_one] with i hr he
  have h := mul_pos he hr
  rwa [div_mul_cancel₀ _ hr.ne'] at h

theorem Approach.sig (Ha : Approach o D rₙ (fun i => lift (bq i)) F) :
    Tendsto (fun i => sigma (D i) (bq i)) F (𝓝 0) := by
  have he := Ha.len.div Ha.project one_ne_zero
  rw [zero_div] at he
  apply he.congr'
  filter_upwards [Ha.pos] with i hr
  rw [Pi.div_apply,div_div_div_cancel_right₀ hr.ne']
  rfl

theorem Approach.proj_zero (Ha : Approach o D rₙ (fun i => lift (bq i)) F) :
    Tendsto (fun i => projection (D i) (bq i)) F (𝓝 0) := by
  have he := Ha.project.mul Ha.spacing
  rw [mul_zero] at he
  apply he.congr'
  filter_upwards [Ha.pos] with i hr
  rw [div_mul_cancel₀ _ hr.ne']

theorem Approach.volume (Ha : Approach o D rₙ (fun i => lift (bq i)) F) :
    Tendsto (fun i => projection (D i) (bq i)^2*size (bq i)) F (𝓝 1) := by
  have he := ((Ha.len.mul Ha.spacing).pow 2).const_sub 1
  rw [mul_zero,zero_pow (by decide : 2 ≠ 0),sub_zero] at he
  apply he.congr'
  filter_upwards [Ha.normed,Ha.pos,Ha.positive] with i hn hr hk
  rw [div_mul_cancel₀ _ hr.ne']
  exact (eq_sub_of_add_eq (fit_unit hk hn)).symm

theorem Approach.grow (Ha : Approach o D rₙ (fun i => lift (bq i)) F) :
    Tendsto (fun i => size (bq i)) F atTop := by
  apply tendsto_atTop.2
  intro k
  have hv := Ha.volume.eventually_const_le (by norm_num : (1:ℝ)/2<1)
  have hh := (Ha.proj_zero.pow 2).mul_const (k:ℝ)
  rw [zero_pow (by decide : 2 ≠ 0),zero_mul] at hh
  filter_upwards [hv,hh.eventually_lt_const (by norm_num : (0:ℝ)<1/2)] with i hi hu
  exact_mod_cast (le_of_mul_le_mul_left (hu.le.trans hi)
    (pos_of_mul_pos_left ((by norm_num : (0:ℝ)<1/2).trans_le hi) (Nat.cast_nonneg _)))

theorem Approach.ratio (Ha : Approach o D rₙ (fun i => lift (bq i)) F) :
    Tendsto (fun i => fourth (D i)/projection (D i) (bq i)^2) F (𝓝 1) := by
  have he := Ha.mass.div (Ha.project.pow 2) (by norm_num)
  rw [one_pow,div_one] at he
  apply he.congr'
  filter_upwards [Ha.pos] with i hr
  rw [Pi.div_apply,div_pow,div_div_div_cancel_right₀ (by positivity)]

theorem Approach.light (Ha : Approach o D rₙ (fun i => lift (bq i)) F) :
    Tendsto (fun i => theta (bq i)) F (𝓝 0) := by
  have he := Ha.ratio.div Ha.volume one_ne_zero
  rw [div_one] at he
  have ht := ((he.sub_const 1).add ((Ha.sig.pow 2).const_mul 11)).const_mul 2
  rw [sub_self,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero,mul_zero] at ht
  apply squeeze_zero' (Eventually.of_forall fun _ => theta_nn _) _ ht
  filter_upwards [Ha.positive,Ha.proj_pos,Ha.sig.eventually_le_const
    (by norm_num : (0:ℝ)<1/8)] with i hk hp hu
  have h := theta_force hk (dir_full (D i) (bq i)).1 (dir_orth hk _) (sigma_nn _ _) hu
  rw [project_additive hk hp] at h
  exact h


structure Form (A : Vec n) (β : Fin n → ℕ) (a : ℝ) (w : Vec n) : Prop where
  pos : 0 < size β
  nn : 0 ≤ a
  unit : normSq w ≤ 1
  length : a=0 ∨ normSq w=1
  perp : QI.orth (coeffs β) w
  eq : unitRow β a w=(fun i => |A i|)

structure Chart (o : Bool) (D : (i : ι) → Vec (N i)) (bq : (i : ι) → Fin (N i) → ℕ)
    (aₙ : ι → ℝ) (W : (i : ι) → Vec (N i)) (F : Filter ι) : Prop
    extends Regime o bq aₙ W F where
  eq : ∀ᶠ i in F, unitRow (bq i) (aₙ i) (W i)=(fun j => |D i j|)

theorem Chart.form (Hc : Chart o D bq aₙ W F) :
    ∀ᶠ i in F, Form (D i) (bq i) (aₙ i) (W i) := by
  filter_upwards [Hc.pos,Hc.nn,Hc.unit,Hc.length,Hc.ortho,Hc.eq] with i hk ha hw hl he hm
  exact ⟨hk,ha,hw,hl,he,hm⟩

theorem Approach.chart (Ha : Approach o D rₙ (fun i => lift (bq i)) F) :
    Chart o D bq (fun i => sigma (D i) (bq i)) (fun i => dir (D i) (bq i)) F where
  grow := Ha.grow
  load := Ha.light.eventually_le_const zero_lt_one
  unit := Eventually.of_forall fun _ => (dir_full _ _).1
  ortho := Ha.positive.mono fun _ hk => dir_orth hk _
  parity := Ha.parity
  light := Ha.light
  small := Ha.sig
  nn := Eventually.of_forall fun _ => sigma_nn _ _
  length := Eventually.of_forall fun _ => (dir_full _ _).2
  eq := by
    filter_upwards [Ha.positive,Ha.normed,Ha.proj_pos] with i hk hn hp
    exact project_unit hk hn hp

theorem Chart.expansion [F.IsCountablyGenerated] (Hc : Chart o D bq aₙ W F) :
    (fun i => loss o (D i)-lead o (bq i) (aₙ i) (W i))
      =o[F] (fun i => scale o (bq i) (aₙ i)) := by
  apply Hc.corrected.congr' _ EventuallyEq.rfl
  filter_upwards [Hc.eq] with i hi
  rw [hi,reflect_loss]

end SmallCaps.Grid


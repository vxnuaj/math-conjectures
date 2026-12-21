import SmallCaps.GridLimits

noncomputable section
namespace SmallCaps.Grid
open Real Finset Filter Topology MeasureTheory
variable {n k j m l : ℕ} {x y z t a b r h s u v B c : ℝ} {o : Bool} {f g : ℝ → ℝ} {A d e w : Vec n} {i : Fin n} {p : Fin n → ℤ}
variable {β : Fin n → ℕ} {S T : Finset (Fin n)}
open Asymptotics

variable {ι : Type*} {F : Filter ι} {N : ι → ℕ}
    {bq : (i : ι) → Fin (N i) → ℕ} {W : (i : ι) → Vec (N i)}
variable {aₙ rₙ tₙ yₙ zₙ : ι → ℝ} {D : (i : ι) → Vec (N i)}

def directional (o : Bool) (w : Vec n) := if o then (0:ℝ) else moment w
def scaledChange (β : Fin n → ℕ) (a : ℝ) (w : Vec n) :=
  √(size β:ℝ)*(moment (addRow β a w)-QI.mAbs (size β))
def responseTerm (o : Bool) (β : Fin n → ℕ) (a : ℝ) (w : Vec n) :=
  theta β/12+a*directional o w

theorem Regime.integerPart (Hr : Regime o bq aₙ W F) :
    (fun i => baseline (bq i)-c₀*(theta (bq i)/12)) =o[F]
      (fun i => scale o (bq i) (aₙ i)) := by
  have hh := gain_lim Hr.grow Hr.par
  have ht := (Hr.light.const_mul 12000).add ((hh.sub_const c₀).abs.div_const 12)
  rw [sub_self,abs_zero,zero_div,mul_zero,add_zero] at ht
  apply minor ht
  filter_upwards [Hr.pos,Hr.parity,Hr.load,Hr.nn] with i hk hp hu ha
  have hl := scale_low o (bq i) ha
  have he := first_correction hp hk hu
  apply (abs_sub_le _ _ _).trans
  apply le_trans (add_le_add he (le_refl _))
  rw [show theta (bq i)/12*unitGain o (size (bq i))-c₀*(theta (bq i)/12) =
      (unitGain o (size (bq i))-c₀)*(theta (bq i)/12) by ring,abs_mul,
    abs_of_nonneg (div_nonneg (theta_nn _) (by norm_num))]
  linarith only [mul_le_mul_of_nonneg_left hl (theta_nn (bq i)),mul_le_mul_of_nonneg_left hl
    (abs_nonneg (unitGain o (size (bq i))-c₀))]

theorem Regime.slopePart (Hr : Regime o bq aₙ W F) :
    (fun i => √(size (bq i):ℝ)*linShift (bq i) (fun j => aₙ i*W i j))
      =o[F] (fun i => scale o (bq i) (aₙ i)) := by
  have ht := Hr.small.const_mul 48
  rw [mul_zero] at ht
  apply minor ht
  filter_upwards [Hr.grow.eventually (eventually_ge_atTop 4),Hr.parity,Hr.load,Hr.nn,
    Hr.unit,Hr.ortho] with i hk hp hu ha hw he
  rw [abs_mul,abs_of_nonneg (sqrt_nonneg _)]
  apply le_trans (shift_bound hp hk hu (QI.scaled_orth he _))
  apply mul_le_mul _ (scale_low o _ ha) (theta_nn _) (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [sqrt_le_iff,QI.scaled_norm]
  exact ⟨ha,mul_le_of_le_one_right (sq_nonneg _) hw⟩

theorem Regime.crossPart (Hr : Regime o bq aₙ W F) :
    (fun i => √(size (bq i):ℝ)*(moment (addRow (bq i) (aₙ i) (W i))-
      moment (coeffs (bq i))-linShift (bq i) (fun j => aₙ i*W i j)-
      aₙ i*atomMean (bq i) (W i))) =o[F] (fun i => scale o (bq i) (aₙ i)) := by
  have ht := Hr.small.const_mul 400000
  rw [mul_zero] at ht
  apply minor ht
  filter_upwards [Hr.pos,Hr.parity,Hr.load,Hr.nn,Hr.unit,
    Hr.small.eventually_le_const zero_lt_one] with i hk hp hu ha hw hb
  rw [abs_mul,abs_of_nonneg (sqrt_nonneg _)]
  apply le_trans (crossings hp hk hu hw ha)
  linarith only [mul_le_mul_of_nonneg_left (scale_sq o (bq i) ha hb) ha]

theorem Regime.atomPart [F.IsCountablyGenerated] (Hr : Regime o bq aₙ W F) :
    (fun i => aₙ i*(√(size (bq i):ℝ)*atomMean (bq i) (W i)-c₀*directional o (W i)))
      =o[F] (fun i => scale o (bq i) (aₙ i)) := by
  cases o
  · have he := (Hr.atom_lim Hr.parity).abs
    rw [abs_zero] at he
    apply minor he
    filter_upwards [Hr.nn] with i hi
    rw [abs_mul,abs_of_nonneg hi,mul_comm]
    exact mul_le_mul_of_nonneg_left (scale_dev false _ _) (abs_nonneg _)
  apply IsLittleO.of_bound
  intro c hc
  filter_upwards [Hr.parity] with i hp
  simp only [odd_atom hp,directional,if_true,mul_zero,sub_zero,norm_zero]
  positivity

theorem Regime.raw [F.IsCountablyGenerated] (Hr : Regime o bq aₙ W F) :
    (fun i => scaledChange (bq i) (aₙ i) (W i)-c₀*responseTerm o (bq i) (aₙ i) (W i))
      =o[F] (fun i => scale o (bq i) (aₙ i)) := by
  apply (((Hr.integerPart.add Hr.slopePart).add Hr.crossPart).add Hr.atomPart).congr' _
    (EventuallyEq.rfl)
  filter_upwards with i
  unfold baseline scaledChange responseTerm
  ring

end SmallCaps.Grid


import SmallCaps.GridAnchors

noncomputable section
namespace SmallCaps.Grid
open Real Finset Filter Topology MeasureTheory
variable {n k j m l : ℕ} {x y z t a b r h s u v B c : ℝ} {o : Bool} {f g : ℝ → ℝ} {A d e w : Vec n} {i : Fin n} {p : Fin n → ℤ}
variable {β : Fin n → ℕ} {S T : Finset (Fin n)}
open Asymptotics

variable {ι : Type*} {F : Filter ι} {N : ι → ℕ}
    {bq : (i : ι) → Fin (N i) → ℕ} {W : (i : ι) → Vec (N i)}
variable {aₙ rₙ tₙ yₙ zₙ : ι → ℝ} {D : (i : ι) → Vec (N i)}

def loss (o : Bool) (A : Vec n) :=
  4*QI.sign o*(moment A-curve o (fourth A))/(c₀*fourth A)

def lead (o : Bool) (β : Fin n → ℕ) (a : ℝ) (w : Vec n) :=
  if o then 2/3*theta β+2*a^2 else 4/3*theta β+4*a*moment w

def combined (o : Bool) (β : Fin n → ℕ) (a : ℝ) (w : Vec n) :=
  theta β+4*QI.sign o*(responseTerm o β a w-a^2/2)

theorem combined_eq (o : Bool) (β : Fin n → ℕ) (a : ℝ) (w : Vec n) :
    combined o β a w=lead o β a w-(if o then 0 else 2*a^2) := by
  cases o <;> simp [combined,lead,QI.sign,responseTerm,directional] <;> ring

theorem lead_box (o : Bool) (β : Fin n → ℕ)
    (ha : 0 ≤ a) (hw : normSq w ≤ 1) (hn : a=0 ∨ normSq w=1) :
    2/3*scale o β a ≤ lead o β a w ∧ lead o β a w ≤ 4*scale o β a := by
  have ht := theta_nn β
  have hlo : 9/16*a ≤ a*moment w := by
    rcases hn with h|h
    · simp [h]
    linarith only [mul_le_mul_of_nonneg_left (moment_lo h) ha]
  have hhi := mul_le_of_le_one_right ha (moment_hi hw)
  cases o <;> simp only [scale,lead,QI.power,Bool.false_eq_true,if_false,if_true] <;>
    constructor <;> linarith only [sq_nonneg a,ht,hlo,hhi,ha]

theorem Regime.normed (Hr : Regime o bq aₙ W F) :
    ∀ᶠ i in F, normSq (unitRow (bq i) (aₙ i) (W i))=1 := by
  filter_upwards [Hr.pos,Hr.ortho,Hr.length] with i hi he hn
  exact row_unit hi he hn

theorem Regime.chord (Hr : Regime o bq aₙ W F) :
    (fun i => size (bq i)*(curve o (fourth (unitRow (bq i) (aₙ i) (W i)))-
      massUnit (size (bq i)))-(-QI.sign o*c₀/4)*theta (bq i))
      =o[F] (fun i => scale o (bq i) (aₙ i)) := by
  have h : Tendsto (fun i => 1/(size (bq i):ℝ)) F (𝓝 0) := tendsto_const_nhds.div_atTop Hr.top
  have ht := slope_lim o Hr.fourth_lim h (Hr.normed.mono fun _ hi => (fourth_pos hi).le)
    (Eventually.of_forall fun _ => by positivity)
  have hv : ∀ᶠ i in F, |theta (bq i)| ≤ 1*scale o (bq i) (aₙ i) := by
    filter_upwards [Hr.nn] with i hi
    rw [abs_of_nonneg (theta_nn _),one_mul]
    exact scale_low _ _ hi
  apply (expanded ht (Hr.q_change o) Hr.nonneg hv).congr' _ EventuallyEq.rfl
  filter_upwards [Hr.pos,Hr.par] with i hi hp
  rw [← anchor hp hi,← slope_eq,unitQ]
  field_simp

theorem Regime.combined_change [F.IsCountablyGenerated] (Hr : Regime o bq aₙ W F) :
    (fun i => unitQ (bq i) (aₙ i) (W i)*loss o (unitRow (bq i) (aₙ i) (W i))-
      combined o (bq i) (aₙ i) (W i)) =o[F] (fun i => scale o (bq i) (aₙ i)) := by
  apply ((Hr.mean_change.sub Hr.chord).const_mul_left (4*QI.sign o/c₀)).congr' _ EventuallyEq.rfl
  filter_upwards [Hr.normed] with i hi
  have hq := fourth_pos hi
  have hc := c_bounds.2.2
  unfold unitChange unitQ loss combined
  cases o <;> simp only [QI.sign,Bool.false_eq_true,if_false,if_true] <;> field_simp <;> ring

theorem Regime.short (Hr : Regime o bq aₙ W F) :
    (fun i => if o then (0:ℝ) else 2*aₙ i^2) =o[F] (fun i => scale o (bq i) (aₙ i)) := by
  have h := Hr.small.const_mul 2
  rw [mul_zero] at h
  apply minor h
  filter_upwards [Hr.nn] with i ha
  have ht := theta_nn (bq i)
  cases o
  · change |2*aₙ i^2| ≤ 2*aₙ i*(theta (bq i)+aₙ i)
    rw [abs_of_nonneg (by positivity)]
    linarith only [mul_nonneg ha ht]
  rw [if_pos rfl,abs_zero]
  exact mul_nonneg (by positivity) (scale_nn _ _ ha)

theorem Regime.corrected [F.IsCountablyGenerated] (Hr : Regime o bq aₙ W F) :
    (fun i => loss o (unitRow (bq i) (aₙ i) (W i))-lead o (bq i) (aₙ i) (W i))
      =o[F] (fun i => scale o (bq i) (aₙ i)) := by
  have he : (fun i => unitQ (bq i) (aₙ i) (W i)*loss o (unitRow (bq i) (aₙ i) (W i))-
      lead o (bq i) (aₙ i) (W i)) =o[F] (fun i => scale o (bq i) (aₙ i)) := by
    apply (Hr.combined_change.sub Hr.short).congr' _ EventuallyEq.rfl
    filter_upwards with i
    rw [combined_eq]
    ring
  have hv : ∀ᶠ i in F, |lead o (bq i) (aₙ i) (W i)| ≤ 4*scale o (bq i) (aₙ i) := by
    filter_upwards [Hr.nn,Hr.unit,Hr.length] with i ha hw hn
    have hh := lead_box o (bq i) ha hw hn
    rw [abs_of_nonneg ((mul_nonneg (by norm_num) (scale_nn _ _ ha)).trans hh.1)]
    exact hh.2
  have ht := Hr.unitQ_lim.inv₀ one_ne_zero
  rw [inv_one] at ht
  apply (expanded ht he Hr.nonneg hv).congr' _ EventuallyEq.rfl
  filter_upwards [Hr.pos,Hr.normed] with i hi hn
  have hq := fourth_pos hn
  rw [inv_mul_cancel_left₀ (by unfold unitQ; positivity),one_mul]

end SmallCaps.Grid


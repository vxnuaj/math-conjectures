import SmallCaps.MassCosts

noncomputable section
namespace SmallCaps.Grid
open Real Finset Filter Topology MeasureTheory
variable {n k j m l : ℕ} {x y z t a b r h s u v B c : ℝ} {o : Bool} {f g : ℝ → ℝ} {A d e w : Vec n} {i : Fin n} {p : Fin n → ℤ}
variable {β : Fin n → ℕ} {S T : Finset (Fin n)}
open Asymptotics

variable {ι : Type*} {F : Filter ι} {N : ι → ℕ}
    {bq : (i : ι) → Fin (N i) → ℕ} {W : (i : ι) → Vec (N i)}
variable {aₙ rₙ tₙ yₙ zₙ : ι → ℝ} {D : (i : ι) → Vec (N i)}
variable {xₙ sₙ uₙ vₙ Bₙ : ι → ℝ} {kₙ : ι → ℕ}

def total (o : Bool) (β : Fin n → ℕ) (a : ℝ) (w : Vec n) (x : ℝ) :=
  if o then 2/3*H β+2*x*a^2 else 4/3*H β+4*x*a*moment w

theorem Form.total_le (h : Form A β a w) (hx : 0 < x) (o : Bool) :
    H β + x*QI.power o a ≤ 2*total o β a w x := by
  have ht := H_nn β
  have ha := h.nn
  cases o
  · have hd : a ≤ 2*a*moment w := by
      rcases h.length with hz|hz
      · simp [hz]
      linarith only [mul_le_mul_of_nonneg_left (moment_lo hz) ha,ha]
    simp only [total,QI.power,Bool.false_eq_true,if_false]
    linarith only [ht,mul_le_mul_of_nonneg_left hd hx.le,mul_nonneg hx.le ha]
  simp only [total,QI.power,if_true]
  linarith only [ht,mul_nonneg hx.le (sq_nonneg a)]

theorem Form.scale_le (h : Form A β a w) (hx : 0 < x)
    (hg : 1/2 ≤ (size β:ℝ)/x) (o : Bool) :
    x*scale o β a ≤ 4*total o β a w x := by
  have hk := h.pos
  have hh : x*theta β ≤ 2*H β := by
    rw [theta,← mul_div_assoc,div_le_iff₀ (by positivity)]
    rw [le_div_iff₀ hx] at hg
    linarith only [mul_le_mul_of_nonneg_right hg (H_nn β)]
  rw [scale,mul_add]
  linarith only [h.total_le hx o,hh,mul_nonneg hx.le (QI.power_nn o h.nn)]

structure Prescribed (o : Bool) (D : (i : ι) → Vec (N i))
    (bq : (i : ι) → Fin (N i) → ℕ) (aₙ : ι → ℝ)
    (W : (i : ι) → Vec (N i)) (xₙ : ι → ℝ) (F : Filter ι) : Prop
    extends Chart o D bq aₙ W F where
  xpos : ∀ᶠ i in F, 0 < xₙ i
  fixed : ∀ᶠ i in F, xₙ i*fourth (D i) = 1

theorem Prescribed.ratio (hp : Prescribed o D bq aₙ W xₙ F) :
    Tendsto (fun i => (size (bq i):ℝ)/xₙ i) F (𝓝 1) := by
  apply hp.unitQ_lim.congr'
  filter_upwards [hp.eq,hp.fixed] with i hi hf
  rw [unitQ,hi,reflect_four,eq_inv_of_mul_eq_one_right hf,div_eq_mul_inv]

theorem Prescribed.shift_factor (hp : Prescribed o D bq aₙ W xₙ F) :
    Tendsto (fun i => ((size (bq i):ℝ)+H (bq i))/xₙ i) F (𝓝 1) := by
  have ht := hp.ratio.mul (hp.light.const_add 1)
  rw [add_zero,mul_one] at ht
  apply ht.congr'
  filter_upwards [hp.pos,hp.xpos] with i hi hx
  rw [theta]; field_simp

theorem Prescribed.approx [F.IsCountablyGenerated] (hp : Prescribed o D bq aₙ W xₙ F) :
    (fun i => loss o (D i)-total o (bq i) (aₙ i) (W i) (xₙ i)/xₙ i)
      =o[F] (fun i => scale o (bq i) (aₙ i)) := by
  have ht := hp.ratio.const_sub 1
  rw [sub_self] at ht
  have hu : ∀ᶠ i in F, |theta (bq i)| ≤ 1*scale o (bq i) (aₙ i) := by
    filter_upwards [hp.nn] with i hi
    rw [abs_of_nonneg (theta_nn _),one_mul]
    exact scale_low o _ hi
  apply (hp.expansion.add ((small_times ht hu).const_mul_left (if o then 2/3 else 4/3))).congr'
    _ EventuallyEq.rfl
  filter_upwards [hp.pos,hp.xpos] with i hi hx
  cases o <;> simp only [lead,theta,total,if_true,Bool.false_eq_true,if_false] <;>
    field_simp <;> ring

theorem Prescribed.relative [F.IsCountablyGenerated] (hp : Prescribed o D bq aₙ W xₙ F)
    (hc : 0 < c) :
    ∀ᶠ i in F, |xₙ i*loss o (D i)-total o (bq i) (aₙ i) (W i) (xₙ i)| ≤
      c*total o (bq i) (aₙ i) (W i) (xₙ i) := by
  filter_upwards [hp.form,hp.xpos,hp.ratio.eventually_const_le (by norm_num : (1:ℝ)/2<1),
    small_bound hp.approx hp.nonneg (show 0 < c/4 by positivity)] with i hf hx hr hu
  have ht := mul_le_mul_of_nonneg_left hu hx.le
  rw [← abs_of_pos hx,← abs_mul,abs_of_pos hx] at ht
  rw [mul_sub,mul_div_cancel₀ _ hx.ne'] at ht
  linarith only [ht,mul_le_mul_of_nonneg_left (hf.scale_le hx hr o) hc.le]

end SmallCaps.Grid


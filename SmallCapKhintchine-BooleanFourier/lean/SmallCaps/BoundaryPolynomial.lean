import SmallCaps.BoundaryTurn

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
variable {L M : ℝ}

def baseLag (o : Bool) (B : ℝ) := if o then (0:ℝ) else B^2

def polynomial (o : Bool) (β : Fin n → ℕ) (w : Vec n) (x t : ℝ) :=
  ((size β+H β)/x)*(gain o x*(x-(size β-H β))) -
  gain o x*(H β^2/x) - gain o x*drift β (t/gain o x) w x + 4*linearTerm β w*t

theorem polynomial_cont (o : Bool) (β : Fin n → ℕ) (w : Vec n) (x : ℝ) :
    Continuous (polynomial o β w x) := by
  unfold polynomial drift nonlinear fourth addRow
  fun_prop

theorem polynomial_zero (hx : 0 < x) (hk : 0 < size β)
    (he : polynomial o β w x t=0) :
    x*fourth (unitRow β (t/gain o x) w)=1 := by
  set a := t/gain o x
  have ht : fourth (unitRow β a w)=radius β a^4*fourth (addRow β a w) := by
    simp only [unitRow,fourth,mul_pow,← mul_sum]
  have hg := gain_pos o hx
  have ha : a*gain o x=t := div_mul_cancel₀ _ hg.ne'
  have hh : x*fourth (addRow β a w)=((size β:ℝ)+a^2)^2 := by
    unfold polynomial at he
    rw [show t/gain o x=a from rfl,← ha,drift,nonlinear,H_eq] at he
    field_simp at he
    apply mul_left_cancel₀ hg.ne'
    linarith only [he]
  rw [ht,mul_left_comm,hh,show 4=2*2 by rfl,pow_mul,radius_sq]
  field_simp

variable (hw : Close o xₙ kₙ h F)
    (he : Extension o kₙ bq W B L M F)
include hw he

theorem Extension.grow : Tendsto (fun i => size (bq i)) F atTop := by
  apply tendsto_atTop.2
  intro k
  filter_upwards [hw.grow.eventually (eventually_ge_atTop k),he.width,he.toll] with i hi hu hd
  have ht : (k:ℝ) ≤ kₙ i := by exact_mod_cast hi
  have hh : (k:ℝ) ≤ size (bq i) := by linarith only [ht,hu,hd,H_nn (bq i)]
  exact_mod_cast hh

theorem Extension.ratio :
    Tendsto (fun i => (size (bq i):ℝ)/xₙ i) F (𝓝 1) := by
  have hh := hw.ratio.add (hw.top.const_div_atTop B)
  rw [add_zero] at hh
  apply hh.congr'
  filter_upwards [he.width] with i hi
  rw [hi,add_div]

theorem Extension.drift_zero (t : ℝ) :
    Tendsto (fun i => gain o (xₙ i)*drift (bq i) (t/gain o (xₙ i)) (W i) (xₙ i))
      F (𝓝 0) := by
  have hl := gain_top o hw.top
  have ht := (hl.const_div_atTop (t^2)).const_mul (16+8*√B)
  rw [mul_zero] at ht
  rw [tendsto_iff_dist_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ ht
  filter_upwards [(he.grow hw).eventually (eventually_gt_atTop 0),he.unit,he.orth,
    (hl.const_div_atTop t).abs.eventually_le_const (by simp : |(0:ℝ)|<1),
    hw.top.eventually (eventually_ge_atTop 1), (he.ratio hw).eventually_le_const
    (by norm_num : (1:ℝ)<2),he.toll] with i hi hu ho ha hx hr hh
  have hg := gain_pos o (zero_lt_one.trans_le hx)
  rw [Real.dist_eq,sub_zero,abs_mul,abs_of_pos hg]
  apply (mul_le_mul_of_nonneg_left (drift_real hi hu ho ha hx hr hh.le) hg.le).trans
  apply le_of_eq
  field_simp

theorem Extension.polynomial_lim (t : ℝ) :
    Tendsto (fun i => polynomial o (bq i) (W i) (xₙ i) t)
      F (𝓝 ((h-baseLag o B)+4*L*t)) := by
  have hg : Tendsto (fun i => gain o (xₙ i)*(B^2/xₙ i)) F (𝓝 (baseLag o B)) := by
    cases o
    · apply tendsto_const_nhds.congr'
      filter_upwards [hw.top.eventually (eventually_gt_atTop 0)] with i hi
      simp only [gain,baseLag,Bool.false_eq_true,if_false,mul_div_cancel₀ _ hi.ne']
    apply ((gain_top true hw.top).const_div_atTop (B^2)).congr'
    filter_upwards [hw.top.eventually (eventually_gt_atTop 0)] with i hi
    have hs := sqrt_pos.mpr hi
    simp only [gain,if_true]
    field_simp
    rw [sq_sqrt hi.le]
  have hs := (he.ratio hw).add (hw.top.const_div_atTop B)
  rw [add_zero] at hs
  have hl := (((hs.mul hw.drift).sub hg).sub (he.drift_zero hw t)).add
    ((he.linear.const_mul 4).mul_const t)
  rw [one_mul,sub_zero] at hl
  apply hl.congr'
  filter_upwards [he.width,he.toll] with i hi hu
  simp only [polynomial,hu,hi,add_sub_cancel_right,add_div]

theorem Extension.root (hn : L≠0) :
    ∃ uₙ : ι → ℝ, Tendsto uₙ F (𝓝 (-(h-baseLag o B)/(4*L))) ∧
      ∀ᶠ i in F, polynomial o (bq i) (W i) (xₙ i) (uₙ i)=0 :=
  affine_cross (fun _ => polynomial_cont _ _ _ _) (he.polynomial_lim hw) (by positivity)

end SmallCaps.Grid


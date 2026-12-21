import SmallCaps.BoundaryFit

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

structure Pocket (o : Bool) (D : (i : ι) → Vec (N i))
    (bq : (i : ι) → Fin (N i) → ℕ) (aₙ : ι → ℝ)
    (W : (i : ι) → Vec (N i)) (xₙ : ι → ℝ) (B : ℝ) (F : Filter ι) : Prop
    extends Prescribed o D bq aₙ W xₙ F where
  limit : Tendsto xₙ F atTop
  toll : ∀ᶠ i in F, H (bq i) ≤ B
  delta : ∀ᶠ i in F, xₙ i*QI.power o (aₙ i) ≤ B

theorem drift_abs (hf : Form A β a w) (hx : 1 ≤ x) (hr : (size β:ℝ)/x ≤ 2)
    (hu : a ≤ 1) (hb : H β ≤ B) :
    |drift β a w x| ≤ (16+8*√B)*a^2 := by
  have ha := hf.nn
  have ht := zero_lt_one.trans_le hx
  have hq : a^4/x ≤ a^2 := by
    rw [div_le_iff₀ ht]
    exact (pow_le_pow_of_le_one ha hu (by decide : 2 ≤ 4)).trans
      (le_mul_of_one_le_right (sq_nonneg _) hx)
  have hh := nonlinear_bounds hf hu
  have hs := mul_le_mul_of_nonneg_right (sqrt_le_sqrt hb) (sq_nonneg a)
  rw [drift,abs_le]
  constructor
  · linarith only [hs,hh.2,sq_nonneg a,show 0 ≤ 2*((size β:ℝ)/x)*a^2+a^4/x by positivity]
  linarith only [hh.1,hq,mul_le_mul_of_nonneg_right hr (sq_nonneg a),
    sq_nonneg a,show 0 ≤ √B*a^2 by positivity]

theorem linear_bdd (hw : normSq w ≤ 1) (hb : H β ≤ B) :
    |linearTerm β w| ≤ B+1 := by
  have he := (H_nn β).trans hb
  apply (pow_le_pow_iff_left₀ (abs_nonneg _) (by positivity) (show (4:ℕ) ≠ 0 by decide)).mp
  rw [Even.pow_abs (by decide : Even (4:ℕ))]
  exact (linear_odd β hw).trans ((pow_le_pow_left₀ (H_nn β)
    (show H β ≤ B+1 by linarith only [hb]) 3).trans
    (pow_le_pow_right₀ (by linarith only [he]) (by decide)))

variable (hp : Pocket o D bq aₙ W xₙ B F)
include hp

theorem Pocket.delta_zero :
    Tendsto (fun i => gain o (xₙ i)*aₙ i^2) F (𝓝 0) := by
  cases o
  · have hh := hp.small.mul_const B
    rw [zero_mul] at hh
    apply squeeze_zero' _ _ hh
    · filter_upwards [hp.xpos] with i hi
      simp only [gain,Bool.false_eq_true,if_false]
      positivity
    filter_upwards [hp.delta,hp.nn] with i hi he
    change xₙ i*aₙ i ≤ B at hi
    change xₙ i*aₙ i^2 ≤ aₙ i*B
    linarith only [mul_le_mul_of_nonneg_left hi he]
  have hh := (gain_top true hp.limit).const_div_atTop B
  apply squeeze_zero' _ _ hh
  · filter_upwards [hp.xpos] with i hi
    exact mul_nonneg (gain_pos _ hi).le (sq_nonneg _)
  filter_upwards [hp.delta,hp.xpos] with i hi he
  simp only [gain,if_true]
  rw [le_div_iff₀ (by positivity),mul_right_comm,← sq,sq_sqrt he.le]
  exact hi

theorem Pocket.drift_zero :
    Tendsto (fun i => gain o (xₙ i)*drift (bq i) (aₙ i) (W i) (xₙ i)) F (𝓝 0) := by
  have ht := hp.delta_zero.const_mul (16+8*√B)
  rw [mul_zero] at ht
  rw [tendsto_iff_dist_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ ht
  filter_upwards [hp.form,hp.limit.eventually (eventually_ge_atTop 1),hp.toll,
    hp.small.eventually_le_const zero_lt_one,hp.ratio.eventually_le_const
    (by norm_num : (1:ℝ)<2)] with i hi hx hh ha hr
  have hg := gain_pos o (zero_lt_one.trans_le hx)
  rw [Real.dist_eq,sub_zero,abs_mul,abs_of_pos hg,mul_left_comm (16+8*√B)]
  exact mul_le_mul_of_nonneg_left (drift_abs hi hx hr ha hh) hg.le

theorem Pocket.shift_zero :
    Tendsto (fun i => xₙ i-((size (bq i):ℝ)-H (bq i))) F (𝓝 0) := by
  have h1 : Tendsto (fun i => H (bq i)^2/xₙ i) F (𝓝 0) := by
    apply bounded_over hp.limit (b:=B^2)
    filter_upwards [hp.toll] with i hi
    rw [abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (H_nn _) hi _
  have h2 := vanishes_bounded hp.small (b:=B+1) ((hp.unit.and hp.toll).mono fun _ h =>
    linear_bdd h.1 h.2)
  have h3 := hp.drift_zero.div_atTop (gain_top o hp.limit)
  have hh := (((h1.sub (h2.const_mul 4)).add h3).div hp.shift_factor one_ne_zero)
  rw [mul_zero,sub_zero,add_zero,zero_div] at hh
  apply hh.congr'
  filter_upwards [hp.form,hp.fixed,hp.xpos] with i hf hq hx
  have hh := hf.shift hx hq
  have ht := hf.pos
  have hb := H_nn (bq i)
  rw [Pi.div_apply,mul_div_cancel_left₀ _ (gain_pos o hx).ne',div_eq_iff (by positivity),mul_comm _ (_ / xₙ i),
    hh,drift]
  ring


theorem Pocket.align (hw : AtWalk o xₙ kₙ F) :
    ∀ᶠ i in F, (size (bq i):ℝ)-H (bq i)=kₙ i := by
  have hh := (hw.near.sub hp.shift_zero).abs
  rw [sub_zero,abs_zero] at hh
  filter_upwards [hh.eventually_lt_const zero_lt_one,hp.par,hw.parity] with i hi hf he
  obtain ⟨j,hj⟩ := shift_grid hf he
  have hv := abs_lt.mp hi
  have ht : -1 < (j:ℝ) ∧ (j:ℝ) < 1 := by constructor <;> linarith only [hv,hj]
  have hm : (-1:ℤ) < j ∧ j < 1 := by exact_mod_cast ht
  have hz : j=0 := by omega
  rw [hz,Int.cast_zero,mul_zero] at hj
  exact sub_eq_zero.mp hj

theorem Pocket.arrive (hw : Close o xₙ kₙ h F) :
    Tendsto (fun i => arrival o (bq i) (aₙ i) (W i) (xₙ i)) F (𝓝 h) := by
  have he : Tendsto (fun i => if o then H (bq i)^2/√(xₙ i) else 0) F (𝓝 0) := by
    cases o
    · exact tendsto_const_nhds
    apply bounded_over (tendsto_sqrt_atTop.comp hp.limit) (b:=B^2)
    filter_upwards [hp.toll] with i hi
    rw [abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (H_nn _) hi _
  have hh := ((hp.shift_factor.mul hw.drift).sub hp.drift_zero).sub he
  rw [one_mul,sub_zero,sub_zero] at hh
  apply hh.congr'
  filter_upwards [hp.align hw.toAtWalk,hp.form,hp.fixed,hp.xpos] with i hi hf hq hx
  rw [← hi,← mul_assoc,mul_comm _ (gain o _),mul_assoc (gain o _),hf.shift hx hq,
    arrival,Grid.drift]
  have ht := sqrt_pos.mpr hx
  cases o
  · simp only [gain,Bool.false_eq_true,if_false]
    field_simp
    ring
  simp only [gain,if_true]
  have hm : √(xₙ i)*(H (bq i)^2/xₙ i)=H (bq i)^2/√(xₙ i) := by
    field_simp
    rw [sq_sqrt hx.le,mul_comm]
  linear_combination hm

end SmallCaps.Grid


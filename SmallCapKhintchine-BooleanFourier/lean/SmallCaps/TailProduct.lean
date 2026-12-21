import SmallCaps.TailFactor

noncomputable section
namespace SmallCaps.GV
open Real Finset MeasureTheory Filter Topology
variable {x y t v u α b : ℝ} {n : ℕ}
open SmallCaps.Tilt
open Complex (I)
variable {h : ℝ} {a : Vec n}

def model (a : Vec n) (t v : ℝ) := quad (-(drift a t*v/t)) (lost a t*v^2/2)*↑(bell v)
def remainder (a : Vec n) (t : ℝ) := deficit a t / t^3
def curve (v : ℝ) := (1+v^2+v^4)*exp (-(3/10)*v^2)

theorem rem_pos (H : Band a t h) : 0 < remainder a t :=
  div_pos H.dpos (pow_pos H.tpos 3)

theorem curve_pos (v : ℝ) : 0 < curve v := by unfold curve; positivity

theorem curve_int : Integrable curve := by
  have hm := gm_integrable (by norm_num : (0:ℝ) < 3/10)
  have he : curve = fun v => gm 0 (3/10) v + gm 2 (3/10) v + gm 4 (3/10) v := by
    funext v
    unfold curve gm
    ring
  rw [he]
  exact ((hm _).add (hm _)).add (hm _)

theorem wave_diff (H : Band a t h) (hv : 0 ≤ v) (hu : h*v ≤ 1/100) :
    ‖psi a t v - rot (-(drift a t*v/t))*↑(exp (lost a t*v^2/2))*↑(bell v)‖ ≤
      60000*remainder a t*curve v := by
  have ht := H.tpos
  have hm := prod_diff (f := fun i => factor (t*a i) (a i*v))
    (g := fun i => wave (t*a i) (a i*v))
    (p := fun i => 2*(t*v^3+v^4)*a i^4) (fun _ => factor_bound _ _)
    (fun _ => wave_bound _ _) (fun _ => coord_wave ht hv _)
    (damping_min a (by linarith only [H.large] : 10 ≤ t) v) univ
  rw [← mul_sum,← fourth] at hm
  rw [← wave_product H.unit ht,psi,← mul_sub,norm_mul,rot_norm,one_mul]
  apply hm.trans
  rw [curve,← mul_assoc]
  have hp : 0 ≤ fourth a := by unfold fourth; positivity
  apply mul_le_mul _ (exp_le_exp.mpr (decay_mid H hv hu)) (exp_pos _).le
    (mul_nonneg (mul_nonneg (by norm_num) (rem_pos H).le) (by positivity))
  have he : t*fourth a ≤ 14424*remainder a t := by
    rw [remainder,← mul_div_assoc,le_div_iff₀ (by positivity)]
    linarith only [H.qscale]
  have he' : fourth a ≤ 14424*remainder a t :=
    (le_mul_of_one_le_left hp (by linarith only [H.large] : 1 ≤ t)).trans he
  have hm' := rem_pos H
  linarith only [mul_le_mul_of_nonneg_right he (show 0 ≤ v^3 by positivity),
    mul_le_mul_of_nonneg_right he' (show 0 ≤ v^4 by positivity),
    mul_nonneg hm'.le (sq_nonneg (v-v^2)),hm',
    mul_nonneg hm'.le (sq_nonneg v),show 0 ≤ remainder a t*v^4 by positivity]

theorem drift_powers (H : Band a t h) :
    drift a t^2 ≤ 1600*deficit a t ∧ drift a t^3 ≤ 640000*deficit a t := by
  have he : drift a t ≤ 400 := by linarith only [H.bound,drift_upper a t]
  have hd : drift a t^2 ≤ 1600*deficit a t := by
    linarith only [drift_upper a t,mul_le_mul_of_nonneg_right he (drift_nonneg a t)]
  exact ⟨hd,by linarith only [hd,mul_le_mul_of_nonneg_right he (sq_nonneg (drift a t))]⟩

theorem rot_price (H : Band a t h) (hv : 0 ≤ v) :
    |-(drift a t*v/t)|^3 + |-(drift a t*v/t)| * |lost a t*v^2/2| + (lost a t*v^2/2)^2 ≤
      1000000 * remainder a t * (1+v^2+v^4) := by
  have ht := H.tpos
  have hd := H.dpos
  have hr := lost_nonneg a t
  have ha := drift_nonneg a t
  have hd' : drift a t ≤ 400 := by linarith only [H.bound,drift_upper a t]
  have hh : t^2 * lost a t ≤ 1200 := by linarith only [deficit_bound a t,H.bound]
  have hu : t^3 * lost a t^2 ≤ 14400 * deficit a t := by
    have hh' : t*lost a t ≤ 1200 := by
      linarith only [hh,mul_nonneg hr (show 0 ≤ t^2-t by nlinarith only [H.large])]
    linarith only [deficit_bound a t,mul_le_mul_of_nonneg_right hh' (show 0 ≤ t^2 * lost a t by positivity)]
  have he : t^2*lost a t*drift a t ≤ 4800*deficit a t := by
    linarith only [deficit_bound a t,mul_le_mul_of_nonneg_left hd' (show 0 ≤ t^2 * lost a t by positivity)]
  rw [abs_neg,abs_of_nonneg (by positivity : 0 ≤ drift a t*v/t),
    abs_of_nonneg (by positivity : 0 ≤ lost a t*v^2/2),remainder]
  field_simp
  linarith only [mul_le_mul_of_nonneg_right (drift_powers H).2 (show 0 ≤ v^3 by positivity),
    mul_le_mul_of_nonneg_right he (show 0 ≤ v^3 by positivity),
    mul_le_mul_of_nonneg_right hu (show 0 ≤ v^4 by positivity),
    mul_nonneg hd.le (sq_nonneg (v-v^2)),hd,mul_nonneg hd.le (sq_nonneg v),
    show 0 ≤ deficit a t*v^4 by positivity]

theorem model_price (H : Band a t h) (hv : 0 ≤ v) :
    ‖rot (-(drift a t*v/t))*↑(exp (lost a t*v^2/2))*↑(bell v)-model a t v‖ ≤
      1000000 * remainder a t * curve v := by
  rw [model,← sub_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (bell_pos _)]
  apply (mul_le_mul_of_nonneg_right (rot_exp _ _) (bell_pos _).le).trans
  have hr := lost_nonneg a t
  rw [max_eq_right (by positivity : 0 ≤ lost a t*v^2/2),mul_assoc _ (exp _),bell,
    ← exp_add,curve,← mul_assoc (1000000 * _)]
  exact mul_le_mul (rot_price H hv) (exp_le_exp.mpr (by
    linarith only [mul_le_mul_of_nonneg_right H.rle (sq_nonneg v),sq_nonneg v]))
    (exp_pos _).le (by have := rem_pos H; positivity)

theorem psi_model (H : Band a t h) (hv : 0 ≤ v) (hu : h*v ≤ 1/100) :
    ‖psi a t v - model a t v‖ ≤ 1060000 * remainder a t * curve v := by
  have hm := dist_triangle (psi a t v)
    (rot (-(drift a t*v/t))*↑(exp (lost a t*v^2/2))*↑(bell v)) (model a t v)
  simp only [dist_eq_norm] at hm
  linarith only [hm,wave_diff H hv hu,model_price H hv]

end SmallCaps.GV


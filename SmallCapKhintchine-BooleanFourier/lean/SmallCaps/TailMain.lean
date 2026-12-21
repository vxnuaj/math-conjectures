import SmallCaps.TailProduct

noncomputable section
namespace SmallCaps.GV
open Real Finset MeasureTheory Filter Topology
variable {x y t v u α b : ℝ} {n : ℕ}
open SmallCaps.Tilt
open Complex (I)
variable {h : ℝ} {a : Vec n}

def curvature (a : Vec n) (t : ℝ) := lost a t/2 - drift a t^2/(2*t^2)
def shift (a : Vec n) (t : ℝ) := curvature a t - drift a t/t^2
def mainTerm (a : Vec n) (t h v : ℝ) :=
  modBell t v + adj t h * bell v + shift a t * (v^2 * bell v)

theorem shift_size (H : Band a t h) :
    |curvature a t| ≤ 810 * deficit a t / t^2 ∧ |shift a t| ≤ 810 * deficit a t / t^2 := by
  have ht := H.tpos
  rw [abs_le,abs_le]
  unfold shift curvature
  constructor <;> constructor <;> field_simp <;>
    linarith only [drift_upper a t,deficit_bound a t,H.dpos,
      drift_nonneg a t,sq_nonneg (drift a t),(drift_powers H).1,
      mul_nonneg (sq_nonneg t) (lost_nonneg a t)]

theorem size_price (H : Band a t h) :
    |adj t h| * |curvature a t| ≤ 64800*remainder a t ∧
    |shift a t| / t^2 ≤ 810*remainder a t := by
  have ht := H.tpos
  have hd := H.dpos
  rw [abs_of_pos (adj_pos H),remainder]
  obtain ⟨hb,hc⟩ := shift_size H
  constructor
  · apply (mul_le_mul (adj_le H) hb (abs_nonneg _) (by positivity)).trans_eq
    field_simp
    norm_num
  apply (div_le_div_of_nonneg_right hc (sq_nonneg t)).trans
  field_simp
  linarith only [H.large]

theorem model_eq (ht : 0 < t) (a : Vec n) (h v : ℝ) :
    ((pole t v+↑(adj t h))*model a t v).re - mainTerm a t h v =
      ((‖weight t v‖-1)*shift a t + adj t h*curvature a t) * (v^2 * bell v) := by
  have he : (pole t v).im = -(v/t)*‖weight t v‖ := by
    rw [pole_im,weight_norm]
    field_simp
  simp only [model,quad,mainTerm,modBell,curvature,shift,Complex.mul_re,
    Complex.mul_im,Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,Complex.I_re,Complex.I_im,
    he,pole_re]
  ring

theorem mod_price (ht : 0 < t) (v : ℝ) : |‖weight t v‖-1| ≤ v^2/t^2 := by
  rw [abs_of_nonpos (sub_nonpos.mpr (weight_le ht v)),weight_norm]
  field_simp
  linarith only [show 0 ≤ v^4 by positivity]

theorem model_cmp (H : Band a t h) (v : ℝ) :
    |((pole t v+↑(adj t h))*model a t v).re - mainTerm a t h v| ≤
      65000*remainder a t*curve v := by
  have ht := H.tpos
  have hp := rem_pos H
  rw [model_eq ht,abs_mul,abs_of_nonneg (mul_nonneg (sq_nonneg v) (bell_pos v).le)]
  have hu : |(‖weight t v‖-1)*shift a t + adj t h*curvature a t| ≤
      810*remainder a t*v^2 + 64800*remainder a t := by
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    apply add_le_add _ (size_price H).1
    apply (mul_le_mul_of_nonneg_right (mod_price ht v) (abs_nonneg _)).trans
    rw [show v^2/t^2*|shift a t| = |shift a t| / t^2 * v^2 by ring]
    exact mul_le_mul_of_nonneg_right (size_price H).2 (sq_nonneg v)
  apply (mul_le_mul_of_nonneg_right hu (mul_nonneg (sq_nonneg v) (bell_pos v).le)).trans
  rw [curve,← mul_assoc,← mul_assoc]
  apply mul_le_mul _ (exp_le_exp.mpr (by linarith only [sq_nonneg v])) (bell_pos _).le (by positivity)
  linarith only [hp,mul_nonneg hp.le (sq_nonneg v),show 0 ≤ remainder a t*v^4 by positivity]

theorem mid_cmp (H : Band a t h) (hv : 0 ≤ v) (hu : h*v ≤ 1/100) :
    |(bandWeight t h v * psi a t v).re - mainTerm a t h v| ≤
      5000000000*remainder a t*curve v := by
  let w := pole t v + ↑(adj t h)
  have he : ‖bandWeight t h v * psi a t v - w*model a t v‖ ≤ 4100000000*remainder a t*curve v := by
    rw [show bandWeight t h v * psi a t v - w * model a t v =
      (bandWeight t h v-w)*psi a t v + w*(psi a t v-model a t v) by ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul]
    apply (add_le_add (mul_le_mul (weight_error H hv hu) (psi_mid H hv hu) (norm_nonneg _)
      (by have := H.tpos; have := H.dpos; positivity))
      (mul_le_mul (pole_adj H v) (psi_model H hv hu) (norm_nonneg _) (by norm_num))).trans
    change remainder a t * _ * _ + _ ≤ _
    have hp := rem_pos H
    have hj : 1+v ≤ 2*(1+v^2+v^4) := by
      linarith only [sq_nonneg (1-v),sq_nonneg v,show 0 ≤ v^4 by positivity]
    have hm := mul_le_mul_of_nonneg_left hj (mul_pos hp (exp_pos (-(3/10)*v^2))).le
    have hk := mul_pos hp (curve_pos v)
    unfold curve at *
    linarith only [hm,hk]
  have hd := (Complex.abs_re_le_norm _).trans he
  rw [Complex.sub_re] at hd
  have hf := model_cmp H v
  unfold w at hd
  exact (abs_sub_le _ _ _).trans ((add_le_add hd hf).trans (by
    linarith only [mul_pos (rem_pos H) (curve_pos v)]))

end SmallCaps.GV


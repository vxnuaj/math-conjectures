import SmallCaps.TailPhase

noncomputable section
namespace SmallCaps.GV
open Real Finset MeasureTheory Filter Topology
variable {x y t v u α b : ℝ} {n : ℕ}
open SmallCaps.Tilt
open Complex (I)
variable {h : ℝ} {a : Vec n}

def edgeRate := (320000000000 * exp 80)⁻¹

theorem edgeRate_pos : 0 < edgeRate := by unfold edgeRate; positivity

theorem variance_floor (hx : |x| ≤ 40) : 1/exp 80 ≤ variance x := by
  rw [variance_eq]
  apply one_div_le_one_div_of_le (by positivity)
  have hm : cosh x ≤ exp 40 := by
    rw [cosh_eq]
    linarith only [exp_le_exp.mpr (le_trans (le_abs_self x) hx),
      exp_le_exp.mpr (le_trans (neg_le_abs x) hx)]
  rw [show (80:ℝ) = 40 + 40 by norm_num,exp_add,← sq]
  exact pow_le_pow_left₀ (cosh_pos x).le hm 2

theorem decay_scatter (H : Band a t h) (v : ℝ) :
    decay a t v ≤ -(scatter a v/(2 * exp 80)) := by
  rw [decay,scatter,sum_div,← sum_neg_distrib]
  apply sum_le_sum
  intro i _
  unfold damping
  apply neg_le_neg
  rw [show sin (a i*v)^2 / (2 * exp 80) = (1/exp 80)*sin (a i*v)^2/2 by ring]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (variance_floor (H.coord i)) (sq_nonneg _)) (by norm_num)

theorem psi_edge (H : Band a t h) (hv : 1/100 ≤ h*v) (hu : h*v ≤ π) :
    ‖psi a t v‖ ≤ exp (-(edgeRate*(π/h-v)^2)) := by
  apply (psi_bound a t v).trans
  apply exp_le_exp.mpr
  apply (decay_scatter H v).trans
  apply neg_le_neg
  have hl : 0 ≤ π/h-v := sub_nonneg.mpr ((le_div_iff₀ H.pos).mpr (by rwa [mul_comm]))
  have hi := pow_le_pow_left₀ hl (scatter_peak H hv hu) 2
  rw [mul_pow,sq_sqrt (scatter_nn a v)] at hi
  rw [edgeRate,inv_mul_eq_div,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hi (exp_pos 80).le]

theorem decay_mid (H : Band a t h) (hv : 0 ≤ v) (hu : h*v ≤ 1/100) :
    decay a t v + v^2/200 ≤ -(3/10)*v^2 := by
  have hh := H.pos
  have hq : fourth a * v^2 ≤ 1/6 := by
    linarith only [mul_le_mul_of_nonneg_right H.qle (sq_nonneg v),
      pow_le_pow_left₀ (mul_nonneg hh.le hv) hu 2]
  apply decay_central H.unit (by linarith only [H.large]) (by linarith only [H.rle])
  linarith only [mul_le_mul_of_nonneg_left hq (sq_nonneg t),
    mul_le_mul_of_nonneg_right (lost_le_fourth a t) (sq_nonneg v)]

theorem psi_mid (H : Band a t h) (hv : 0 ≤ v) (hu : h*v ≤ 1/100) :
    ‖psi a t v‖ ≤ exp (-(3/10)*v^2) :=
  (psi_bound a t v).trans (exp_le_exp.mpr (by linarith only [decay_mid H hv hu,sq_nonneg v]))

end SmallCaps.GV


import SmallCaps.TailNormal

noncomputable section
namespace SmallCaps.GV
open Real Finset MeasureTheory Filter Topology
variable {x y t v u α b : ℝ} {n : ℕ}
open SmallCaps.Tilt
open Complex (I)
variable {h : ℝ} {a : Vec n}

theorem markov_shift (a : Vec n) (ht : 0 < t) :
    upperTail a t ≤ t * call a (t-1/t) := by
  rw [upperTail,call,← E_mul]
  apply E_le
  intro x
  split_ifs with hx
  · have he : 1/t ≤ lin a x - (t-1/t) := by linarith only [hx]
    apply le_trans _ (mul_le_mul_of_nonneg_left (he.trans (le_max_left _ _)) ht.le)
    field_simp
    exact le_rfl
  exact mul_nonneg ht.le (le_max_right _ _)

theorem challenge_low (ha : normSq a = 1) (ht : 0 < t)
    (hc : gaussTail t ≤ upperTail a t) :
    deficit a t * modMass t ≤ movedIntegral a t 1 := by
  have hm : scaleTail t * gaussTail t ≤ scale t * call a (t-1/t) := by
    rw [show scale t = scaleTail t * t by unfold scale scaleTail; ring,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hc.trans (markov_shift a ht)) (scaleTail_pos ht).le
  rw [mod_tail ht,moved_cube ha ht] at hm
  have hg : 0 ≤ modMass t := by
    rw [← mod_tail ht]
    exact (mul_pos (scaleTail_pos ht) (tail_pos _)).le
  have he : deficit a t ≤ exp (deficit a t-1) := by
    linarith only [add_one_le_exp (deficit a t-1)]
  apply (mul_le_mul_of_nonneg_right he hg).trans
  apply (mul_le_mul_of_nonneg_left hm (exp_pos _).le).trans_eq
  rw [← mul_assoc,← exp_add,show deficit a t - 1 + (1-deficit a t) = 0 by ring,exp_zero,one_mul]

theorem challenge_bound (ha : normSq a = 1) (ht : 1000 ≤ t)
    (hc : gaussTail t ≤ upperTail a t) :
    deficit a t ≤ 1 + 200/t^2 := by
  have ht' : 0 < t := by linarith only [ht]
  have hd := deficit_pos ha ht'
  have hm := challenge_low ha ht' hc
  have hq : t^2 * modMass t ≥ (t^2-1)*mass0 := by
    have hi := normal_cap ht'
    rw [mod_identity ht'] at hi
    linarith only [hi]
  have hb : deficit a t * ((t^2-1)*mass0) ≤ t^2 * movedIntegral a t 1 := by
    linarith only [mul_le_mul_of_nonneg_right hq hd.le,mul_le_mul_of_nonneg_left hm (sq_nonneg t)]
  have ht2 : 1000000 ≤ t^2 := by nlinarith only [ht]
  rcases le_total (1/3) (lost a t) with hr|hr
  · have hl : 19/20 * deficit a t ≤ 63/50*t := by
      apply le_of_mul_le_mul_right _ mass0_pos
      linarith only [mul_le_mul_of_nonneg_left (modMass_lower (by linarith only [ht] : 24/5 ≤ t)) hd.le,
        hm,moved_upper ht' a 1]
    exfalso
    linarith only [hl,deficit_bound a t,mul_le_mul_of_nonneg_left hr (sq_nonneg t),
      mul_le_mul_of_nonneg_right ht ht'.le,ht']
  have hs := (moved_bounds ha (by linarith only [ht]) hr 1).2
  have hp : |1-drift a t| ≤ 1+4*deficit a t := by
    rw [abs_le]
    constructor <;> linarith only [drift_upper a t,drift_nonneg a t,hd]
  have he : t^2 * (13*lost a t + penalty t (1-drift a t)) ≤ 2+164*deficit a t := by
    unfold penalty
    rw [mul_add,mul_div_cancel₀ _ (by positivity : t^2 ≠ 0)]
    linarith only [hp,deficit_bound a t]
  have hh : deficit a t * (t^2-165) ≤ t^2 + 2 := by
    apply le_of_mul_le_mul_right _ mass0_pos
    linarith only [hb,mul_le_mul_of_nonneg_left hs (sq_nonneg t),
      mul_le_mul_of_nonneg_left (normal_cap ht') (sq_nonneg t),
      mul_le_mul_of_nonneg_right he mass0_pos.le]
  apply le_of_mul_le_mul_right _ (show 0 < t^2-165 by linarith only [ht2])
  apply hh.trans
  field_simp
  linarith only [ht2]

end SmallCaps.GV


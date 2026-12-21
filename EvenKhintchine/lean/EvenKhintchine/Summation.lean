import EvenKhintchine.Peak
import EvenKhintchine.Periodic

noncomputable section
namespace EK.Transition
open Real Set MeasureTheory
variable {m k j : ℕ} {p x : ℝ} {f g : ℝ → ℝ}

theorem jump_cont (m : ℕ) : Continuous (jump m) := (power_cont ..).sub (signed_cont _)
theorem jump_abs (m : ℕ) (x : ℝ) : |jump m x| ≤ 2 :=
  (abs_sub _ _).trans (by linarith [power_le m 1 x,signed_abs m x])

theorem jump_sum (m : ℕ) (hp : 2 ≤ p) :
    HasSum (fun k => jumpCell m k p) (jumpRay m p) := by
  have h := ray_sum m 0 (weigh_int (p:=p) 0 (by linarith) (jump_cont m).measurable (jump_abs m))
  simp only [zero_add] at h
  exact h

theorem jump_outer (m : ℕ) (hp : 2 ≤ p) :
    jumpRay m p = outer m 0 p (power m 1) - outer m 0 p (signed m) :=
  outer_sub m 0 (by linarith) (power_cont ..).measurable (signed_cont _).measurable
    (power_le _ _) (signed_abs _)

theorem cell_sub (m k : ℕ) (hp : 2 ≤ p) (hf : Continuous f) (hg : Continuous g)
    (hf' : ∀ x, |f x| ≤ 1) (hg' : ∀ x, |g x| ≤ 1) :
    cell m k (weigh p (fun u => f u-g u)) =
      cell m k (weigh p f) - cell m k (weigh p g) := by
  have hp' : 0 < p := by linarith
  have hi := (weigh_int k hp' hf.measurable hf').mono_set
    (show lobe k ⊆ Ioi (edge k) from Ioc_subset_Ioi_self)
  have hj := (weigh_int k hp' hg.measurable hg').mono_set
    (show lobe k ⊆ Ioi (edge k) from Ioc_subset_Ioi_self)
  rw [cell,cell,cell,← mul_sub,← integral_sub hi hj]
  simp only [weigh,mul_sub]

theorem Packed.cell_le (h : Packed m g) (hp : 2 ≤ p) (k : ℕ) :
    |cell m k (weigh p g)| ≤ 96*seriesDom k := by
  rw [mul_comm]
  refine (cell_dom _ _ (h.block_int _) ?_).trans
    (mul_le_mul_of_nonneg_left (h.block _) (dom_nn _))
  intro u hu
  rw [weigh,abs_mul,abs_of_nonneg (wt_range hp (lobe_ge hu)).1]
  exact mul_le_mul_of_nonneg_right
    ((wt_dom hp (lobe_ge hu)).trans (dom_le (lobe_mem hu).1)) (abs_nonneg _)

theorem packed_unit (hm : 0 < m) : Packed m (power m 1) :=
  packed_power (by omega) hm (by norm_num)

theorem jump_le (hm : 0 < m) (hp : 2 ≤ p) (k : ℕ) :
    |jumpCell m k p| ≤ 192*seriesDom k := by
  unfold jumpCell jump
  rw [cell_sub m k hp (power_cont ..) (signed_cont _)
    (power_le _ _) (signed_abs _)]
  exact (abs_sub _ _).trans (by
    linarith only [(packed_unit hm).cell_le hp k,(packed_signed hm).cell_le hp k])

theorem jump_ge (m : ℕ) (hp : 2 ≤ p) : jumpCell m 0 p ≤ jumpRay m p := by
  have hs := jump_sum m hp
  rw [← hs.tsum_eq]
  apply hs.summable.le_tsum
  intro k _
  unfold jumpCell cell lobe
  apply mul_nonneg (sqrt_nonneg _)
  apply setIntegral_nonneg measurableSet_Ioc
  intro u hu
  have h : u ∈ lobe k := hu
  apply mul_nonneg (wt_range hp (lobe_ge h)).1
  rw [jump,power,one_mul,← abs_pow,signed]
  exact sub_nonneg.mpr (le_abs_self _)

namespace Pattern
variable (a : Pattern m)

theorem tail_sum (hp : 2 ≤ p) (j : ℕ) :
    HasSum (fun k => a.piece (j+k) p) (a.tail j p) := by
  have h := ray_sum m j (weigh_int (p:=p) j (by linarith) a.delta_cont.measurable a.delta_abs)
  rw [tail,← outer_sub m j (by linarith : 0 < p)
    (signed_cont m).measurable a.P_cont.measurable (signed_abs _) a.P_abs]
  exact h

theorem first_tail (hp : 2 ≤ p) :
    a.tail 0 p = a.piece 0 p + a.tail 1 p := by
  have h (j) : a.tail j p = ray m j (weigh p a.delta) :=
    (outer_sub m j (by linarith) (signed_cont m).measurable a.P_cont.measurable
      (signed_abs _) a.P_abs).symm
  rw [h,h]
  exact ray_split m 0 (weigh_int _ (by linarith : 0 < p) a.delta_cont.measurable a.delta_abs)

theorem tail_abs (hp : 2 ≤ p) :
    a.excess 0 p = jumpRay m p + a.tail 0 p := by
  rw [excess,tail,jump_outer _ hp];ring

theorem bill_sum (hp : 2 ≤ p) :
    HasSum (fun k => a.bill k p) (a.excess 0 p) := by
  rw [a.tail_abs hp]
  have h := a.tail_sum hp 0
  rw [show (fun k => a.piece (0+k) p) = (fun k => a.piece k p) by simp] at h
  exact (jump_sum m hp).add h

theorem piece_le (hm : 512*a.w+8 ≤ (m:ℝ)) (hp : 2 ≤ p) (k : ℕ) :
    |a.piece k p| ≤ 192*seriesDom k := by
  have hm' : 0 < m := by exact_mod_cast (show (0:ℝ) < m by linarith [a.w_nn])
  unfold piece delta
  rw [cell_sub m k hp (signed_cont m) a.P_cont (signed_abs _) a.P_abs]
  exact (abs_sub _ _).trans (by
    linarith only [(packed_signed hm').cell_le hp k,(packed_P a hm).cell_le hp k])

theorem bill_le (hm : 512*a.w+8 ≤ (m:ℝ)) (hp : 2 ≤ p) (k : ℕ) :
    |a.bill k p| ≤ 384*seriesDom k := by
  have hm' : 0 < m := by exact_mod_cast (show (0:ℝ) < m by linarith [a.w_nn])
  unfold bill
  exact (abs_add_le _ _).trans (by linarith only [jump_le hm' hp k,a.piece_le hm hp k])
end Pattern
end EK.Transition

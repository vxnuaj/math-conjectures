import EvenKhintchine.SliceSum
import EvenKhintchine.RootCost

/-! The high-sum comparison at each radius. -/
noncomputable section
namespace EK.Slice
open Real Finset Layer

variable {m : ℕ} {q p u : ℝ}

theorem scale_total (hm : 6 ≤ m) (ho : Odd (m+1)) (hu : u ∈ Set.Icc (0:ℝ) 1)
    (hq : 0 < q) (hr : q ≤ 1) :
    scale m u ^ (q+2) ≤ 128*(m:ℝ)^2*total (m+1) q := by
  have h0 : (6:ℝ) ≤ m := by exact_mod_cast hm
  have h1 : 0 < (m:ℝ)-1 := by linarith
  have ht := total_lower (by omega) ho hq hr
  rw [Nat.cast_add,Nat.cast_one,show (m:ℝ)+1-2=m-1 by ring] at ht
  have hT : 0 ≤ total (m+1) q :=
    nonneg_of_mul_nonneg_right (le_trans (by positivity) ht) (by positivity)
  have hs := scale_pos (by omega : 0 < m) u
  have h2 : scale m u^2 ≤ 2*((m:ℝ)-1) := by
    rw [scale_sq];nlinarith [hu.1,hu.2]
  have h3 : scale m u^q ≤ 2*((m:ℝ)-1)^(q/2) := by
    have h := rpow_le_rpow (sq_nonneg _) h2 (by positivity : 0 ≤ q/2)
    rw [← rpow_two,← rpow_mul hs.le,show 2*(q/2)=q by ring,
      mul_rpow (by norm_num) h1.le] at h
    exact h.trans (mul_le_mul_of_nonneg_right
      ((rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
        (by linarith : q/2 ≤ 1)).trans_eq (rpow_one _)) (by positivity))
  have h4 : scale m u^q ≤ 64*(m:ℝ)*total (m+1) q := by linarith only [h3,ht,hT]
  rw [rpow_add hs,rpow_two]
  exact (mul_le_mul h4 (by linarith only [h2] : scale m u^2 ≤ 2*(m:ℝ)) (sq_nonneg _)
    (by positivity)).trans_eq (by ring)

theorem scale_reserve (hm : 6 ≤ m) (ho : Odd (m+1)) (hu : u ∈ Set.Icc (0:ℝ) 1)
    (hq : 0 < q) (hr : q ≤ 1) :
    scale m u^(q+2)*(q/(40000*(m:ℝ)^2)) ≤ factor q/5*total (m+1) q := by
  have hm0 : 0 < m := by omega
  have ht := scale_total hm ho hu hq hr
  have hs := scale_pos hm0 u
  have hT : 0 ≤ total (m+1) q :=
    nonneg_of_mul_nonneg_right (le_trans (by positivity) ht) (by positivity)
  have he : 128*q/40000 ≤ factor q/5 := by
    unfold factor
    linarith only [hq,sq_nonneg q,show 0 ≤ q^3 by positivity]
  apply le_trans (mul_le_mul_of_nonneg_right ht (by positivity))
  apply le_trans _ (mul_le_mul_of_nonneg_right he hT)
  field_simp
  exact le_rfl

theorem normal_frame {w : Fin (m+1) → ℝ} (hw : Frame w) : Normal w := by
  refine ⟨?_,hw.sq⟩
  simpa [sums] using hw.sum

theorem coordinate_point (m : ℕ) : Coordinate (point m) := by
  refine ⟨normal_frame (point_frame m),by simp [sums,point,ite_pow],?_⟩
  intro z
  have hv : value (point m) z = EK.sign (z 0) := by simp [value,point,ite_mul]
  rw [hv]
  cases z 0 <;> norm_num [EK.sign]

theorem compare (hm : 6 ≤ m) (he : Even m) (hp : 2 < p) (hr : p < 3) :
    comparison m p := by
  intro w hw u hu
  have ho : Odd (m+1) := he.add_odd odd_one
  have hm0 : 0 < m := by omega
  rcases hu.1.eq_or_lt with h0|h0
  · subst u
    rw [show vec 0 w = vec 0 (point m) by funext i;simp [vec,row],point_vec]
    simp
  have hq := sub_pos.mpr hp
  have ht : p-2 < 1 := by linarith
  have hs := scale_pos hm0 u
  have hg := score_sum (by omega) ho (normal_frame hw) (coordinate_point m) hq ht h0 hu.2
  have h1 := row_sum ho w u (p-2)
  have h2 := row_sum ho (point m) u (p-2)
  rw [sub_add_cancel,row_eq hm0] at h1 h2
  rw [point_vec] at h2
  have h3 := scale_reserve hm ho hu hq ht.le
  rw [sub_add_cancel] at h3
  have hh := mul_le_mul_of_nonneg_right h3
    (mul_nonneg (pow_nonneg h0.le 3) hw.loss_nn)
  have heq : loss w = 1-sums w 3 := rfl
  rw [heq] at hh ⊢
  apply le_of_mul_le_mul_left _ (rpow_pos_of_pos hs p)
  linear_combination hh + 2*hg + h1 - h2

end EK.Slice

namespace EK.Transition
open Real Finset
variable {m : ℕ} {p : ℝ}

theorem odd_split (hm : 6 ≤ m) (he : Even m) (hp : 2 < p) (hu : p < 3) :
    SplitGap m (1/3600000) p := by
  intro a ha
  rcases le_total (∑ i,|a i|) (√(m:ℝ)) with hl|hl
  · apply le_max_of_le_right
    linarith only [SqrtChord.low hm he ha hl hp hu,
      mul_nonneg (sub_nonneg.mpr hp.le) (padCost_nn a)]
  exact Layer.high (by omega) he hp hu (Slice.compare hm he hp hu) ha hl

end EK.Transition

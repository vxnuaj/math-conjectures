import Covering.Examples

/-! Both kinds of variance tie occur. The pendant triangle has the
factor two at an explicit integer demand for all degrees. -/
open Real Finset Filter Topology
noncomputable section
namespace Covers.Product

private lemma l4 : log 4 = 2 * log 2 := by
  have h := log_pow 2 2
  norm_num at h
  exact h

namespace Tie

theorem limits :
    peak G = log 2 ∧ frontVar G (-1) = 0 ∧ frontVar G 1 = (log 2)^2/2 := by
  have ma : mProfile G a = log 2 := by
    rw [mean_table,first]; norm_num; ring
  have mb : mProfile G b = log 2 := by
    rw [mean_table,second]; norm_num [l4]; ring
  have va : vProfile G a = 0 := by
    rw [var_table,ma,first]; norm_num
  have vb : vProfile G b = (log 2)^2/2 := by
    rw [var_table,mb,second]; norm_num [l4]; ring
  have h := two.extrema G reduction (ma.trans mb.symm) (by rw [va,vb]; positivity)
  rwa [ma,va,vb] at h

end Tie

namespace Positive

theorem limits :
    peak G = (14 * log 2 + 3 * log 3)/17 ∧
    frontVar G (-1) = 42 * (log 3 - log 2)^2/289 ∧
    frontVar G 1 = frontVar G (-1) + 8 * (log 2)^2/17 := by
  have ma : mProfile G a = (14 * log 2 + 3 * log 3)/17 := by
    rw [mean_table,first]; norm_num; ring
  have mb : mProfile G b = (14 * log 2 + 3 * log 3)/17 := by
    rw [mean_table,second]; norm_num [l4]; ring
  have va : vProfile G a = 42 * (log 3 - log 2)^2/289 := by
    rw [var_table,ma,first]; norm_num; ring
  have vb : vProfile G b = vProfile G a + 8 * (log 2)^2/17 := by
    rw [va,var_table,mb,second]; norm_num [l4]; ring
  have h := two.extrema G reduction (ma.trans mb.symm)
    (by rw [vb]; exact le_add_of_nonneg_right (by positivity))
  rw [h.1,h.2.1,h.2.2,vb,ma,va]
  exact ⟨rfl,rfl,rfl⟩

theorem distinct : 0 < sMinus G ∧ sMinus G < sPlus G := by
  have hp : 0 < log 2 := log_pos (by norm_num)
  have hq : 0 < log 3 - log 2 := sub_pos.mpr (log_lt_log (by norm_num) (by norm_num))
  unfold sMinus sPlus
  rw [limits.2.2,limits.2.1]
  exact ⟨by positivity, sqrt_lt_sqrt (by positivity) (lt_add_of_pos_right _ (by positivity))⟩

end Positive

namespace Pendant

theorem limits : peak G = log 2 / 2 ∧ frontVar G (-1) = (log 2)^2/4 ∧
    frontVar G 1 = (log 2)^2/4 := by
  have ma : mProfile G a = log 2 / 2 := by rw [mean_table,first]; norm_num; ring
  have mb : mProfile G b = log 2 / 2 := by rw [mean_table,second]; norm_num; ring
  have va : vProfile G a = (log 2)^2/4 := by rw [var_table,ma,first]; norm_num; ring
  have vb : vProfile G b = (log 2)^2/4 := by rw [var_table,mb,second]; norm_num; ring
  have h := two.extrema G reduction (ma.trans mb.symm) (by rw [va,vb])
  rwa [ma,va,vb] at h

theorem factor_two :
    Tendsto (relative G 2 (fun d => 2^(d/2))) atTop (𝓝 2) := by
  have hp : 0 < log 2 := log_pos (by norm_num)
  apply central G simple.2 simple.1
  · intro d _
    rw [Fintype.card_fin]
    exact ⟨show 0 < (2:ℕ)^(d/2) by positivity, (Nat.pow_le_pow_left (by decide : 2 ≤ 4) _).trans (Nat.pow_le_pow_right (by decide) (by omega))⟩
  · rw [sMinus,limits.2.1]; positivity
  apply (const_sqrt (-log 2)).squeeze' (const_sqrt 0)
  · filter_upwards with d
    rw [drift,gapLog,limits.1,Nat.cast_pow,Nat.cast_ofNat,log_pow]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have h : (d:ℝ) ≤ 2*((d/2:ℕ):ℝ)+1 := by exact_mod_cast (show d ≤ 2*(d/2)+1 by omega)
    nlinarith
  filter_upwards with d
  rw [drift,gapLog,limits.1,Nat.cast_pow,Nat.cast_ofNat,log_pow]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have h : 2*((d/2:ℕ):ℝ) ≤ (d:ℝ) := by exact_mod_cast (show 2*(d/2) ≤ d by omega)
  nlinarith

end Pendant
end Covers.Product

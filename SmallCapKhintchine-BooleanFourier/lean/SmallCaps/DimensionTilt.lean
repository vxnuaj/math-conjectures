import SmallCaps.OptimalTilt

noncomputable section
namespace SmallCaps.Tilt
open Real Finset MeasureTheory
variable {n : ℕ} {a : Vec n} {t v x b r z : ℝ}


/-! Finite variational result. The same dimension n occurs in the
competitor, the witness and the exponential stability penalty. -/

theorem equal_level_lower (hn : 0 < n) (ht : 16 ≤ t) (hs : t^2/n ≤ 1/100) :
    (1-14*(t^2/n))*prediction n t ≤ call (equalRow n) (level n t) := by
  have ht₀ : 0 < t := by linarith only [ht]
  have h := moved_flat_lower hn ht hs
  rw [normal_identity ht₀] at h
  apply le_of_mul_le_mul_left _ (scale_pos ht₀)
  rw [level_eq hn ht₀,moved_cube (equalRow_unit hn) ht₀]
  unfold prediction normalCall flatLoss
  linarith only [mul_le_mul_of_nonneg_left h (exp_pos (flatDrift n t-deficit (equalRow n) t)).le]

theorem any_level_upper (ha : normSq a = 1) (ht : 16 ≤ t) (hs : t^2/n ≤ 1/100) :
    call a (level n t) * exp ((deficit a t-flatLoss n t)/4) ≤
      (1+15*(t^2/n))*prediction n t := by
  have ht₀ : 0 < t := by linarith only [ht]
  have h : movedIntegral a t (flatDrift n t) ≤
      (1+15*(t^2/n))*exp (3/4*(deficit a t-flatLoss n t))*normalIntegral t := by
    rcases le_total (lost a t) (1/3) with h|h
    · exact moved_flat_low ha ht hs h
    exact moved_flat_high ha ht hs h
  rw [normal_identity ht₀] at h
  apply le_of_mul_le_mul_left _ (scale_pos ht₀)
  rw [← mul_assoc,level_eq (unit_size ha) ht₀,moved_cube ha ht₀]
  have he := mul_le_mul_of_nonneg_left h
    (exp_pos (flatDrift n t-deficit a t+(deficit a t-flatLoss n t)/4)).le
  have he' : exp (flatDrift n t-deficit a t+(deficit a t-flatLoss n t)/4) *
      exp (3/4*(deficit a t-flatLoss n t)) = exp (flatDrift n t-flatLoss n t) := by
    rw [← exp_add]
    congr 1
    ring
  unfold prediction normalCall
  rw [← he',exp_add (flatDrift n t - deficit a t)]
  rw [exp_add (flatDrift n t - deficit a t)] at he
  linarith only [he]

theorem dimension_tilt (hn : 0 < n) (ht : 16 ≤ t) (hs : t^2/n ≤ 1/100) :
    (1-14*(t^2/n))*prediction n t ≤ call (equalRow n) (level n t) ∧
    ∀ a : Vec n, normSq a = 1 →
      call a (level n t) * exp (t^4/(128*n)*spread a) ≤
        (1+15*(t^2/n))*prediction n t := by
  refine ⟨equal_level_lower hn ht hs,fun a ha => ?_⟩
  apply le_trans _ (any_level_upper ha ht hs)
  apply mul_le_mul_of_nonneg_left _ (call_nonneg a _)
  rw [exp_le_exp,show t^4/(128*n)*spread a = t^4/(32*n)*spread a/4 by ring]
  exact div_le_div_of_nonneg_right
    (spread_loss ha (by linarith only [ht]) (by linarith only [hs])) (by norm_num)

theorem dimension_rigidity (ha : normSq a = 1) (ht : 16 ≤ t) (hs : t^2/n ≤ 1/100)
    (hc : call (equalRow n) (level n t) ≤ call a (level n t)) :
    deficit a t-flatLoss n t ≤ 135*(t^2/n) ∧ spread a ≤ 4320/t^2 := by
  have hn := unit_size ha
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have ht' : 0 < t := by linarith only [ht]
  have hu := any_level_upper ha ht hs
  have hl := (equal_level_lower hn ht hs).trans hc
  have hp := prediction_pos n (show 4 ≤ t by linarith only [ht])
  have he : (1-14*(t^2/n))*((deficit a t-flatLoss n t)/4+1) ≤ 1+15*(t^2/n) := by
    apply le_of_mul_le_mul_right _ hp
    rw [mul_right_comm]
    exact (mul_le_mul hl (add_one_le_exp _)
      (by have h := flatLoss_min ha ht' (by linarith only [hs]); linarith only [h])
      (call_nonneg _ _)).trans hu
  have hd : 0 ≤ deficit a t-flatLoss n t :=
    sub_nonneg.mpr (flatLoss_min ha ht' (by linarith only [hs]))
  have h : deficit a t-flatLoss n t ≤ 135*(t^2/n) := by
    linarith only [he,hd,mul_le_mul_of_nonneg_right hs hd]
  refine ⟨h,?_⟩
  have hl' := (spread_loss ha ht' (by linarith only [hs])).trans h
  field_simp at hl' ⊢
  linarith only [hl']

end SmallCaps.Tilt


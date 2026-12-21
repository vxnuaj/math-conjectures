import SmallCaps.SpreadScalar

noncomputable section
namespace SmallCaps.Tilt
open Real Finset MeasureTheory
variable {n : ℕ} {a : Vec n} {t v x b r z : ℝ}


/-! The saddle of the equal row and quantitative optimality of its
exponential moment. -/

def spread (a : Vec n) := ∑ i, (|a i| - 1/√(n:ℝ))^2
def flatLoss (n : ℕ) (t : ℝ) := deficit (equalRow n) t
def flatDrift (n : ℕ) (t : ℝ) := drift (equalRow n) t
def level (n : ℕ) (t : ℝ) := √(n:ℝ)*tanh (t/√(n:ℝ))
def prediction (n : ℕ) (t : ℝ) := exp (flatDrift n t-flatLoss n t) * normalCall t

theorem spread_nonneg (a : Vec n) : 0 ≤ spread a := by unfold spread; positivity

theorem flatLoss_formula (n : ℕ) (t : ℝ) :
    flatLoss n t = n*loss (t/√(n:ℝ)) := by
  simp [flatLoss,deficit,equalRow,div_eq_mul_inv]

theorem flatDrift_formula (hn : 0 < n) (t : ℝ) :
    flatDrift n t = t^2-t*level n t := by
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hr := sqrt_pos.mpr hp
  simp only [flatDrift,drift,equalRow,mul_one_div,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,level]
  field_simp
  rw [sq_sqrt hp.le]
  ring

theorem level_eq (hn : 0 < n) (ht : 0 < t) : level n t = t-flatDrift n t/t := by
  rw [flatDrift_formula hn]
  field_simp
  ring

theorem prediction_pos (n : ℕ) (ht : 4 ≤ t) : 0 < prediction n t :=
  mul_pos (exp_pos _) (normalCall_pos ht)

theorem flatLoss_bound (hn : 0 < n) (t : ℝ) :
    flatLoss n t ≤ t^4/(12*n) := by
  apply (deficit_fourth _ _).trans
  rw [equalRow_fourth hn]
  exact le_of_eq (by ring)

theorem flatLoss_lower (hn : 0 < n) (t : ℝ) :
    t^4/(12*n+16/5*t^2) ≤ flatLoss n t := by
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hr := sqrt_pos.mpr hp
  rw [flatLoss_formula]
  apply le_trans _ (mul_le_mul_of_nonneg_left (loss_rational _) hp.le)
  unfold denom
  rw [div_pow,div_pow,sq_sqrt hp.le,show √(n:ℝ)^4=(n:ℝ)^2 by
    rw [show (4:ℕ)=2*2 by rfl,pow_mul,sq_sqrt hp.le]]
  exact le_of_eq (by field_simp)

theorem flatLost_bound (hn : 0 < n) (t : ℝ) :
    lost (equalRow n) t ≤ t^2/n := by
  apply (lost_le_fourth _ _).trans
  rw [equalRow_fourth hn,mul_one_div]

theorem spread_loss (ha : normSq a = 1) (ht : 0 < t) (hs : t^2/n ≤ 1/4) :
    t^4/(32*n)*spread a ≤ deficit a t - flatLoss n t := by
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (unit_size ha)
  have hr := sqrt_pos.mpr hn
  let b := t/√(n:ℝ)
  have hb : 0 < b := by unfold b; positivity
  have hs' : b^2 = t^2/n := by rw [show b = _ from rfl,div_pow,sq_sqrt hn.le]
  have hb' : b ≤ 1/2 := by nlinarith only [hb,hs,hs']
  have h (i : Fin n) : t^4/(32*n) * (|a i| - 1/√(n:ℝ))^2 ≤
      loss (t*a i)-loss b-(1-tanh b/b)/2*(t^2*a i^2-b^2) := by
    have h := tangent_distance hb hb' (mul_nonneg ht.le (abs_nonneg (a i)))
    have he : loss (t*|a i|) = loss (t*a i) := by
      rcases le_total 0 (a i) with hu|hu
      · rw [abs_of_nonneg hu]
      rw [abs_of_nonpos hu,mul_neg,loss,loss,neg_sq,cosh_neg]
    rw [tangentError,he,mul_pow,sq_abs,hs'] at h
    rw [hs']
    apply le_trans _ h
    unfold b
    exact le_of_eq (by ring)
  have hh := sum_le_sum (s := univ) fun i _ => h i
  simp only [← mul_sum,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
  unfold normSq at ha
  rw [ha,hs',mul_div_cancel₀ _ hn.ne',mul_one,sub_self,mul_zero,sub_zero] at hh
  rw [flatLoss_formula]
  exact hh

theorem flatLoss_min (ha : normSq a = 1) (ht : 0 < t) (hs : t^2/n ≤ 1/4) :
    flatLoss n t ≤ deficit a t :=
  sub_nonneg.mp ((mul_nonneg (by positivity) (spread_nonneg a)).trans (spread_loss ha ht hs))

end SmallCaps.Tilt


import SmallCaps.SwitchParam

noncomputable section
namespace SmallCaps.Switch
open Real Finset Filter Topology MeasureTheory
variable {m n k j l : ℕ} {x y z t a b r h θ : ℝ}

theorem beta_pos (m : ℕ) (ht : 0 < t) : 0 < beta m t := div_pos ht (den_pos _ _)

theorem beta_noise (m : ℕ) (t : ℝ) : 1-m*(beta m t)^2 = 1/(den m t)^2 := by
  have h := den_pos m t
  unfold beta
  field_simp
  linarith only [den_sq m t]

theorem beta_high (ho : Odd m) (ht : 0 < t) : beta m t < 1/√(m:ℝ) := by
  have hp : 0 < (m:ℝ) := Nat.cast_pos.mpr ho.pos
  have h := den_pos m t
  have hv := beta_pos m ht
  rw [lt_div_iff₀ (by positivity),← sq_lt_sq₀ (by positivity) (by positivity),mul_pow,
    sq_sqrt hp.le,one_pow]
  linarith only [beta_noise m t,show 0 < 1/(den m t)^2 by positivity]

theorem beta_covers (ho : Odd m) (hb : 0 < b) (hu : b < 1/√(m:ℝ)) :
    ∃ t, 0 < t ∧ beta m t = b := by
  have hp : 0 < (m:ℝ) := Nat.cast_pos.mpr ho.pos
  have h1 := (lt_div_iff₀ (by positivity)).mp hu
  have hh := pow_lt_pow_left₀ h1 (by positivity) (by decide : 2 ≠ 0)
  rw [mul_pow,sq_sqrt hp.le,one_pow] at hh
  have he : 0 < 1-m*b^2 := by linarith
  let r := √(1-m*b^2)
  have hr : 0 < r := sqrt_pos_of_pos he
  refine ⟨b/r,by positivity,?_⟩
  have hd : den m (b/r) = 1/r := by
    apply (sq_eq_sq₀ (den_pos _ _).le (by positivity)).mp
    rw [den_sq]
    field_simp
    linarith only [show r^2 = 1-m*b^2 from sq_sqrt he.le]
  rw [beta,hd]
  field_simp

theorem G_beta (m : ℕ) (ht : 0 < t) : G m (beta m t) = Kval m t := by
  have hp := den_pos m t
  have hr : √(1-m*(beta m t)^2) = 1/den m t := by
    rw [beta_noise,← one_pow 2 (M := ℝ),← div_pow,sqrt_sq (by positivity),one_pow]
  rw [G_eval (beta_pos m ht).le (by rw [hr]; positivity)]
  rw [hr,beta,show t/den m t / (1/den m t) = t by field_simp,Kval]
  ring

theorem level_slope (ho : Odd m) (ht : 0 < t) : slope m (level m t) t := by
  have hh : (m:ℝ) ≠ 0 := (Nat.cast_pos.mpr ho.pos).ne'
  exact ⟨ht,(mul_div_cancel₀ _ hh).symm⟩

theorem slope_level (ho : Odd m) (hs : slope m θ t) : level m t = θ := by
  have := ho.pos
  rw [level,hs.2,mul_div_cancel_left₀ _ (by positivity)]

theorem level_high (ho : Odd m) (t : ℝ) : level m t < u m := by
  have hp : 0 < (m:ℝ) := Nat.cast_pos.mpr ho.pos
  rw [level,div_lt_iff₀ hp,mul_comm (u m)]
  exact sub_pos.mp (loss_pos ho t)

theorem G_strict (ho : Odd m) : StrictMonoOn (G m) (Set.Ioo 0 (1/√(m:ℝ))) := by
  intro b hb c hc hbc
  obtain ⟨s,hs,rfl⟩ := beta_covers ho hb.1 hb.2
  obtain ⟨t,ht,rfl⟩ := beta_covers ho hc.1 hc.2
  rw [G_beta m hs,G_beta m ht]
  exact Kval_mono ho hs.le ht.le ((beta_mono m).lt_iff_lt.mp hbc)

theorem J_strict (ho : Odd m) {v : ℝ} (hx : slope m x t) (hy : slope m y v) (h : x < y) :
    J m x t < J m y v := by
  rw [← slope_level ho hx,← slope_level ho hy] at h ⊢
  exact Fval_mono ho hx.1.le hy.1.le ((level_mono ho).lt_iff_lt.mp h)

end SmallCaps.Switch


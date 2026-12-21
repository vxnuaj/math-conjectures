import SmallCaps.Inverse

/-! A tunable joint estimate and sharp leading local loss coefficients. -/
noncomputable section
namespace SmallCaps
open Finset Real
variable {n : ℕ} {a : Vec n} {s : Finset (Fin n)} {f : Cube n → ℝ} {h ρ : ℝ}

theorem tunable_point {t y b : ℝ} (hh : 0 < h) (ht : 1 ≤ |t|) (hf : |b| ≤ 1)
    (hr : 0 < ρ) (hr' : ρ ≤ 1) :
    b*y + ((1-ρ/2)*h)*|b - sg t| ≤ sg t*y + (1/ρ^3)*cost h t y := by
  have hp : 0 < ρ * (h * |t|) := mul_pos hr (mul_pos hh (by linarith))
  have hw : |b - sg t| ≤ 2 := by
    have hs : |sg t| = 1 := by unfold sg; split <;> simp
    linarith [abs_sub b (sg t)]
  have e : (b - sg t) * (h*t) = - |b - sg t| * (h*|t|) := by
    unfold sg
    split
    · rename_i ht'
      rw [abs_of_nonneg ht', abs_of_nonpos (sub_nonpos.mpr (abs_le.mp hf).2)]
      ring
    · rename_i ht'
      rw [abs_of_neg (lt_of_not_ge ht'), abs_of_nonneg (sub_nonneg.mpr (abs_le.mp hf).1)]
      ring
  have l := quartic_loss hp (abs_nonneg (y-h*t)) (abs_nonneg (b - sg t)) hw
  rw [mul_pow,div_mul_eq_div_div] at l
  have k := le_abs_self ((b - sg t) * (y-h*t))
  rw [abs_mul] at k
  have d := mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hh.le ht)
    (mul_nonneg (show 0 ≤ 1-ρ/2 by linarith) (abs_nonneg (b - sg t)))
  unfold cost
  simp only [div_eq_mul_inv] at l ⊢
  linarith only [e, l, k, d]

theorem tunable_scalar {K e : ℝ} (hk : 1 ≤ K) (hh : 0 < h) (he : 0 ≤ e)
    (heq : e + K*h^2 = 1) (hr : 0 < ρ) (hr' : ρ ≤ 1)
    (hsmall : 200*e ≤ ρ^4*h^2) :
    1/ρ^3 * ((1377/32)/h^3 * e^2) ≤ ρ/2*(√K - K*h) := by
  have hk' : 0 < K := by linarith
  have hs := sq_sqrt hk'.le
  have hroot : 4 ≤ 5*√K*h := by
    apply (sq_le_sq₀ (by norm_num : (0:ℝ) ≤ 4) (by positivity : 0 ≤ 5*√K*h)).mp
    rw [mul_pow,mul_pow,hs]
    have hi : ρ^4 ≤ 1 := pow_le_one₀ hr.le hr'
    linarith only [hsmall,heq,mul_le_mul_of_nonneg_right hk (sq_nonneg h),
      mul_le_mul_of_nonneg_right hi (sq_nonneg h)]
  have htop : √K*h ≤ 1 := by
    apply (sq_le_sq₀ (by positivity : 0 ≤ √K*h) zero_le_one).mp
    rw [mul_pow,hs]; linarith
  have he' : e ≤ 9/4*h*(√K-K*h) := by
    have hy := mul_nonneg (sub_nonneg.mpr hroot) (sub_nonneg.mpr htop)
    have hy' : (√K)^2 * h^2 = K*h^2 := by rw [hs]
    linarith only [heq,hy,hy',sq_nonneg (1-√K*h)]
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hsmall he,
    mul_le_mul_of_nonneg_right he' (show 0 ≤ ρ^4*h^2 by positivity),sq_nonneg e]

theorem tunable_joint (ha : normSq a = 1) (hn : Near a s h) (hf : bounded f)
    (hr : 0 < ρ) (hr' : ρ ≤ 1) (hs : 200*normSq (remainder a s h) ≤ ρ^4*h^2) :
    E (fun x => f x * lin a x) + ((1-ρ/2)*h)*E (fun x => |f x - sg (block s a x)|)
      + (1-ρ/2)*(M s.card/2)*flatDistanceSq a s ≤ M s.card := by
  have h₁ : E (fun x => f x * lin a x) +
      ((1-ρ/2)*h)*E (fun x => |f x - sg (block s a x)|) ≤
      E (fun x => sg (block s a x) * lin a x) +
        (1/ρ^3)*E (fun x => cost h (block s a x) (lin a x)) := by
    rw [← E_mul,← E_mul,← E_add,← E_add]
    exact E_le fun x => tunable_point hn.pos (block_gap hn.odd a x) (hf x) hr hr'
  rw [block_correlation a rfl hn.odd] at h₁
  have he : 0 ≤ normSq (remainder a s h) := by unfold normSq; positivity
  have h₂ := tunable_scalar (by exact_mod_cast hn.odd.pos : 1 ≤ (s.card:ℝ))
    hn.pos he (residual_energy ha hn) hr hr' hs
  have h₃ := mul_le_mul_of_nonneg_left (cost_bound hn) (by positivity : 0 ≤ 1/ρ^3)
  have h₄ : M s.card / 2 * flatDistanceSq a s = M s.card - mass s a * u s.card := by
    have hpos := sqrt_pos_of_pos (Nat.cast_pos.mpr hn.odd.pos : (0:ℝ) < s.card)
    unfold flatDistanceSq M
    field_simp
  rw [mul_assoc (1-ρ/2) (M s.card/2), h₄, hn.mean, M]
  rw [hn.mean] at h₁
  linarith only [h₁,h₃,mul_le_mul_of_nonneg_right h₂ (u_pos hn.odd.pos).le]

theorem flat_loss_ceiling (hn : Near a s h) :
    M s.card - moment a ≤ M s.card/2 * flatDistanceSq a s := by
  have hpos := sqrt_pos_of_pos (Nat.cast_pos.mpr hn.odd.pos : (0:ℝ) < s.card)
  have h₁ := support_le a (f := fun x => sg (block s a x)) (fun _ => sg_bound _)
  rw [← support_identity,block_correlation a rfl hn.odd] at h₁
  have h₂ : M s.card/2 * flatDistanceSq a s = M s.card - mass s a * u s.card := by
    unfold flatDistanceSq M
    field_simp
  linarith

theorem tunable_K (ha : normSq a = 1) (hn : Near a s h)
    (hr : 0 < ρ) (hr' : ρ ≤ 1) (hs : 200*normSq (remainder a s h) ≤ ρ^4*h^2) :
    (1-ρ/2)*(M s.card/2)*flatDistanceSq a s ≤ M s.card - moment a ∧
    M s.card - moment a ≤ M s.card/2 * flatDistanceSq a s := by
  refine ⟨?_,flat_loss_ceiling hn⟩
  have l := tunable_joint ha hn (f := fun x => sg (lin a x)) (fun _ => sg_bound _) hr hr' hs
  simp only [sg_mul] at l
  have h₁ : 0 ≤ (1-ρ/2)*h := mul_nonneg (by linarith) hn.pos.le
  have h₂ : 0 ≤ E (fun x => |sg (lin a x) - sg (block s a x)|) := by unfold E; positivity
  unfold moment
  linarith only [l, mul_nonneg h₁ h₂]

theorem tunable_F (hw : 0 < W f) (hn : Near (direction f) s h) (hf : bounded f)
    (hr : 0 < ρ) (hr' : ρ ≤ 1)
    (hs : 200*normSq (remainder (direction f) s h) ≤ ρ^4*h^2) :
    (M s.card + √(W f)) * ((1-ρ/2)*h) *
      E (fun x => |f x - sg (block s (direction f) x)|) ≤ V s.card - W f := by
  obtain ⟨ha,he⟩ := normalize hw
  have l := tunable_joint ha hn hf hr hr' hs
  rw [he] at l
  have hd : 0 ≤ flatDistanceSq (direction f) s := by
    rw [flatDistanceSq_eq ha hn.odd.pos]
    unfold normSq
    positivity
  have hp := M_pos hn.odd.pos
  have hz := mul_nonneg (mul_nonneg (by linarith : 0 ≤ 1-ρ/2)
    (by positivity : 0 ≤ M s.card/2)) hd
  have hh : 0 ≤ M s.card + √(W f) := by positivity
  unfold V
  linarith only [mul_le_mul_of_nonneg_left l hh,mul_nonneg hh hz,sq_sqrt hw.le]

end SmallCaps

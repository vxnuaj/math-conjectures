import SmallCaps.MajorMean

noncomputable section
namespace SmallCaps
open Real Finset
variable {n k : ℕ} {a : Vec n} {B δ : ℝ}

theorem cap_positive (ha : normSq a = 1) (hc : cap a B) : 0 < B := by
  have hn : normSq a ≠ 0 := by rw [ha]; norm_num
  obtain ⟨i,_,hi⟩ := exists_ne_zero_of_sum_ne_zero hn
  exact (abs_pos.mpr (fun he => hi (by simp [he]))).trans_le (hc i)

def capScale (a : Vec n) (B : ℝ) : Vec n := fun i => a i / B

theorem capScale_cap (hc : cap a B) (hb : 0 < B) : cap (capScale a B) 1 := by
  intro i
  rw [capScale,abs_div,abs_of_pos hb]
  exact (div_le_one hb).mpr (hc i)

theorem capScale_sq (ha : normSq a = 1) (B : ℝ) : normSq (capScale a B) = 1/B^2 := by
  simp only [normSq,capScale,div_pow,← Finset.sum_div]
  rw [← normSq,ha]

theorem capScale_moment (a : Vec n) (hb : 0 < B) : moment (capScale a B) = moment a / B := by
  simp only [moment,E,lin,capScale,div_mul_eq_mul_div,← Finset.sum_div,abs_div,abs_of_pos hb]
  ring

theorem odd_cap_width (hb : 0 < B) (hu : B^2 ≤ 1) :
    ∃ k : ℕ, Odd k ∧ 1 ≤ (k:ℝ)*B^2 ∧ k*B^2 ≤ 1+2*B^2 := by
  have h : 1 ≤ 1/B^2 := (one_le_div (by positivity)).mpr hu
  let x := (1/B^2-1)/2
  refine ⟨2*⌈x⌉₊+1,⟨⌈x⌉₊,rfl⟩,?_⟩
  push_cast
  have h₁ := Nat.le_ceil x
  have h₂ := Nat.ceil_lt_add_one (show 0 ≤ x by unfold x; linarith)
  unfold x at h₁ h₂
  constructor
  · rw [← div_le_iff₀ (by positivity : 0 < B^2)]
    linarith only [h₁]
  rw [← le_div_iff₀ (by positivity : 0 < B^2),add_div,mul_div_cancel_right₀ _ (by positivity)]
  linarith only [h₂]

theorem cap_correction {y z : ℝ} (hz : 0 < z) (hy : 1 ≤ y) (hy' : y^2 ≤ 1+2*z) :
    y * (1 - (y^2-1)/(2*(y^2+z))) ≤ 1 + 3/2*z^2 := by
  have he : y-1 ≤ z := by linarith [sq_nonneg (y-1)]
  have h₁ : (y-1)^2 ≤ z^2 := pow_le_pow_left₀ (by linarith) he 2
  have h₂ : y ≤ y^2+z := by nlinarith
  have h₃ : 1 ≤ y^2+z := hy.trans h₂
  have h₄ := mul_le_mul h₁ h₂ (by linarith) (sq_nonneg z)
  have h₅ := mul_le_mul_of_nonneg_right he hz.le
  have h₆ := mul_le_mul_of_nonneg_left h₃ (sq_nonneg z)
  field_simp
  linarith only [h₄,h₅,h₆]

theorem highWalk_cap (hk : 1 ≤ (k:ℝ)*B^2) (hu : B^2 ≤ 1/4) :
    highWalk k * (1 + 3/2*(B^2)^2) ≤ 1+B^2/4+2*(B^2)^2 := by
  have hk0 : 0 < (k:ℝ) := by
    by_contra! h
    linarith only [hk,mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg B)]
  have h₁ : 1/(k:ℝ) ≤ B^2 := (div_le_iff₀ hk0).mpr (by rw [mul_comm]; exact hk)
  have h₂ : (1/4)/(k:ℝ) ≤ B^2/4 := by
    linarith only [show (1/4)/(k:ℝ) = (1/k)/4 by ring,h₁]
  have h₃ : (1/16)/(k:ℝ)^2 ≤ (B^2)^2/16 := by
    linarith only [show (1/16)/(k:ℝ)^2 = (1/k)^2/16 by ring,
      pow_le_pow_left₀ (by positivity) h₁ 2]
  have h₄ : highWalk k ≤ 1+B^2/4+(B^2)^2/16 := by
    unfold highWalk
    linarith only [h₂,h₃]
  have h₅ : highWalk k ≤ 5/4 := by
    linarith only [h₄,hu,pow_le_pow_left₀ (sq_nonneg B) hu 2]
  linarith only [h₄,mul_le_mul_of_nonneg_right h₅ (sq_nonneg (B^2)),sq_nonneg (B^2)]


theorem majorMean_upper (ha : normSq a = 1) (hc : cap a B) (hu : B^2 ≤ 1/4) :
    B * majorMean (capScale a B) ≤ √(2/π) * (1+B^2/4+2*(B^2)^2) := by
  have hb := cap_positive ha hc
  obtain ⟨k,ho,hk,hk'⟩ := odd_cap_width hb (by linarith)
  have hm : normSq (capScale a B) ≤ k := by
    rw [capScale_sq ha]
    exact (div_le_iff₀ (by positivity)).mpr hk
  have h := majorMean_compare (capScale_cap hc hb) ho hm
  rw [capScale_sq ha] at h
  let y := B*√(k:ℝ)
  have he : y^2 = k*B^2 := by
    rw [show y = B*√(k:ℝ) from rfl,mul_pow,sq_sqrt (by positivity),mul_comm]
  have hy0 : 0 ≤ y := by unfold y; positivity
  have hy : 1 ≤ y := by nlinarith only [he,hk,hy0]
  have hp := cap_correction (sq_pos_of_pos hb) hy (he.trans_le hk')
  have hM : M k * y = B * (k*u k) := by
    unfold M y
    linear_combination B*u k * sq_sqrt (show 0 ≤ (k:ℝ) by positivity)
  have hstep : u (k+2) = k*u k/(k+1) := by
    rw [eq_div_iff (by positivity)]
    exact (u_step ho).trans (mul_comm _ _)
  calc
    _ ≤ B * (k*u k - (k - 1/B^2)/2 * u (k+2)) := mul_le_mul_of_nonneg_left h hb.le
    _ = M k * (y * (1 - (y^2-1)/(2*(y^2+B^2)))) := by
      rw [← mul_assoc _ y,hM,hstep,he]
      have h' : 0 < k * B^2 + B^2 := by positivity
      field_simp
    _ ≤ M k * (1 + 3/2*(B^2)^2) := mul_le_mul_of_nonneg_left hp (M_pos ho.pos).le
    _ ≤ √(2/π) * highWalk k * (1 + 3/2*(B^2)^2) :=
      mul_le_mul_of_nonneg_right (walk_enclosure ho).2 (by positivity)
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (highWalk_cap hk hu) (by positivity)

theorem majorMean_gap (ha : normSq a = 1) (hc : cap a B) (hb : B^2 ≤ δ) (hu : δ ≤ 1/4)
    (hv : (1-δ)*B^2 ≤ normalizedError (moment a)) :
    majorMean (capScale a B) - moment (capScale a B) ≤ √(2/π)*B*(9/4*δ) := by
  have hB := cap_positive ha hc
  have hh := majorMean_upper ha hc (hb.trans hu)
  have hp : 0 < √(2/π) := by positivity
  have hl : (1+(1-δ)*B^2/4)*√(2/π) ≤ moment a := by
    apply (le_div_iff₀ hp).mp
    unfold normalizedError at hv
    linarith only [hv]
  rw [capScale_moment a hB]
  apply le_of_mul_le_mul_left _ hB
  rw [mul_sub,mul_div_cancel₀ _ hB.ne']
  linarith only [hh,hl,mul_le_mul_of_nonneg_left hb (mul_nonneg hp.le (sq_nonneg B))]

end SmallCaps


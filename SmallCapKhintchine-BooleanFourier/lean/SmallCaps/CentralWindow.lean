import SmallCaps.CosWindow

noncomputable section
namespace SmallCaps
open Real MeasureTheory Set
variable {n k : ℕ} {a : Vec n} {B δ t : ℝ}

theorem cos_five (t : ℝ) :
    cos (5*t) = cos t * (12*cos t^2-11) + cos t * (16*(sin t^2)^2) := by
  rw [show 5*t = 3*t+2*t by ring,cos_add,cos_three_mul,cos_two_mul,sin_three_mul,sin_two_mul]
  ring_nf
  simp only [show sin t^4 = (sin t^2)^2 by ring, sin_sq]
  ring

def cosMinor (k : ℕ) (t : ℝ) := 12*cos t^(k+3) - 11*cos t^(k+1)

theorem cosMinor_eq (k : ℕ) (t : ℝ) :
    cosMinor k t = cos t^(k+1) * (12*cos t^2-11) := by
  rw [cosMinor,show k+3 = k+1+2 by omega,pow_add]
  ring

theorem cosMinor_outside (k : ℕ) (hl : rim ≤ |t|) (hu : |t| ≤ π/2) :
    cosMinor k t ≤ 0 := by
  have hr : 0 < cos rim := by
    apply cos_pos_of_mem_Ioo
    unfold rim
    exact ⟨by linarith [pi_pos],by linarith [pi_pos]⟩
  have h := cos_five rim
  rw [rim_eq,cos_pi_div_two] at h
  have he : 12*cos rim^2-11 ≤ 0 := by
    apply nonpos_of_mul_nonpos_right _ hr
    linarith only [h,mul_nonneg hr.le (show 0 ≤ 16*(sin rim^2)^2 by positivity)]
  have hc := cos_nonneg_of_mem_Icc (x := t) (abs_le.mp hu)
  have ht : cos t ≤ cos rim := by
    rw [← cos_abs t]
    exact cos_le_cos_of_nonneg_of_le_pi rim_pos.le (by linarith [pi_pos]) hl
  rw [cosMinor_eq]
  apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
  linarith only [he,pow_le_pow_left₀ hc ht 2]

theorem cosMinor_inside (ha : cap a 1) (hk : normSq a ≤ k)
    (ht : t ∈ Icc (-rim) rim) : cosMinor k t ≤ cos (5*t)*cubeCos a t := by
  have ht' := abs_le.mpr ht
  have hl : |t| < π/2 := ht'.trans_lt (by unfold rim; linarith [pi_pos])
  have hc := cos_nonneg_of_mem_Icc (x := t) (abs_le.mp hl.le)
  have h : cos t^k ≤ cubeCos a t := by
    have hs := cubeCos_low ha hk (abs_nonneg t) hl
    rw [cos_abs,show cubeCos a |t| = cubeCos a t from by
      rcases le_total 0 t with h|h
      · rw [abs_of_nonneg h]
      rw [abs_of_nonpos h,cubeCos_even]] at hs
    apply le_trans _ hs
    apply le_add_of_nonneg_right
    apply mul_nonneg (div_nonneg (sub_nonneg.mpr hk) (by norm_num))
    rw [pow_add]
    exact sub_nonneg.mpr (mul_le_of_le_one_right (by positivity)
      (by nlinarith [cos_le_one t]))
  apply le_trans _ (mul_le_mul_of_nonneg_left h (window_nonneg ht))
  rw [cosMinor_eq,pow_succ,cos_five]
  linarith only [mul_nonneg (pow_nonneg hc k) (mul_nonneg hc
    (show 0 ≤ 16*(sin t^2)^2 by positivity))]

theorem cosMinor_compare (ha : cap a 1) (hk : normSq a ≤ k) :
    (∫ t in -(π/2)..π/2, cosMinor k t) ≤ windowIntegral a 0 := by
  have hi (l r : ℝ) : IntervalIntegrable (cosMinor k) volume l r := by
    apply Continuous.intervalIntegrable
    unfold cosMinor
    fun_prop
  have hn (l r : ℝ) (hl : l ≤ r) (h : ∀ t ∈ Icc l r, rim ≤ |t| ∧ |t| ≤ π/2) :
      (∫ t in l..r, cosMinor k t) ≤ 0 := by
    have he := intervalIntegral.integral_mono_on hl (hi l r)
      (intervalIntegrable_const (c := (0:ℝ))) (fun t ht =>
        cosMinor_outside k (h t ht).1 (h t ht).2)
    simpa using he
  have hr : rim ≤ π/2 := by unfold rim; linarith [pi_pos]
  have hn₁ := hn (-(π/2)) (-rim) (neg_le_neg hr) (by
    rintro t ⟨ht,ht'⟩
    rw [abs_of_nonpos (by linarith [rim_pos] : t ≤ 0)]
    exact ⟨by linarith,by linarith⟩)
  have hn₂ := hn rim (π/2) hr (by
    rintro t ⟨ht,ht'⟩
    rw [abs_of_nonneg (rim_pos.le.trans ht)]
    exact ⟨ht,ht'⟩)
  unfold windowIntegral
  simp only [zero_add]
  have h := intervalIntegral.integral_mono_on (neg_le_self rim_pos.le) (hi _ _)
    (Continuous.intervalIntegrable ((show Continuous (fun t => cos (5*t)) by fun_prop).mul
      (cubeCos_cont a)) _ _) (fun t ht => cosMinor_inside ha hk ht)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi _ rim) (hi _ _),
    ← intervalIntegral.integral_add_adjacent_intervals (hi _ (-rim)) (hi _ _)]
  simp only [Pi.mul_apply] at h
  linarith only [hn₁,hn₂,h]


theorem half_period_cos (j : ℕ) :
    (∫ t in -(π/2)..π/2, cos t^(2*j)) = π*u (2*j+1) := by
  induction j with
  | zero =>
    norm_num [u,intervalIntegral.integral_const]
  | succ j ih =>
    have ho : Odd (2*j+1) := ⟨j,rfl⟩
    have hs := u_step ho
    push_cast at hs
    rw [show 2*(j+1)+1 = 2*j+1+2 by omega,show 2*(j+1) = 2*j+2 by omega,
      integral_cos_pow,ih,cos_neg,cos_pi_div_two]
    simp only [zero_pow (Nat.succ_ne_zero _),zero_mul,sub_zero,zero_div,zero_add]
    push_cast
    field_simp
    linarith only [hs]

theorem odd_period_cos (ho : Odd k) :
    (∫ t in -(π/2)..π/2, cos t^(k+1)) = π*u (k+2) := by
  obtain ⟨j,rfl⟩ := ho
  rw [show 2*j+1+1 = 2*(j+1) by omega,show 2*j+1+2 = 2*(j+1)+1 by omega]
  exact half_period_cos _

theorem cosMinor_integral (ho : Odd k) :
    (∫ t in -(π/2)..π/2, cosMinor k t) = π*u (k+2)*(1-12/(k+3)) := by
  have ho' := ho.add_even (show Even 2 by decide)
  have hs := u_step ho'
  push_cast at hs
  unfold cosMinor
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    odd_period_cos ho',odd_period_cos ho]
  field_simp
  linarith only [hs]


theorem central_factor (ho : Odd k) (hb : 0 < B) (hu : B^2 ≤ 1/16)
    (hk : k*B^2 ≤ 1+2*B^2) :
    √(2/π)*B*(1-2*B^2) ≤ u (k+2) := by
  have ho' := ho.add_even (show Even 2 by decide)
  have hp : 0 < √((k+2:ℕ):ℝ) := by positivity
  apply le_of_mul_le_mul_left _ hp
  apply le_trans _ (walk_enclosure ho').1
  have he : B*√((k+2:ℕ):ℝ) ≤ 1 + 2*B^2 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_sqrt (by positivity)]
    push_cast
    linarith only [hk,sq_nonneg (B^2)]
  have hg : B*√((k+2:ℕ):ℝ)*(1-2*B^2) ≤ lowWalk (k+2:ℕ) := by
    apply le_trans _ (le_add_of_nonneg_right (by positivity))
    linarith only [sq_nonneg (B^2),mul_le_mul_of_nonneg_right he
      (show 0 ≤ 1-2*B^2 by linarith)]
  linarith only [mul_le_mul_of_nonneg_left hg (show 0 ≤ √(2/π) by positivity)]

theorem central_lower (ha : normSq a = 1) (hc : cap a B) (hu : B^2 ≤ 1/16) :
    π*√(2/π)*B*(1-14*B^2) ≤ windowIntegral (capScale a B) 0 := by
  have hb := cap_positive ha hc
  obtain ⟨k,ho,hk,hk'⟩ := odd_cap_width hb (by linarith)
  have hm : normSq (capScale a B) ≤ k := by
    rw [capScale_sq ha]
    exact (div_le_iff₀ (by positivity)).mpr hk
  apply le_trans _ (cosMinor_compare (capScale_cap hc hb) hm)
  rw [cosMinor_integral ho, mul_assoc π]
  have he : 1-12*B^2 ≤ 1-12/(k+3) := by
    apply sub_le_sub_left
    rw [div_le_iff₀ (by positivity)]
    linarith only [hk,sq_nonneg B]
  have h := mul_le_mul (central_factor ho hb hu hk') he
    (show 0 ≤ 1-12*B^2 by linarith) (u_pos (show 0 < k+2 by omega)).le
  linarith only [mul_le_mul_of_nonneg_left h pi_pos.le,
    show 0 ≤ π*√(2/π)*B*(B^2)^2 by positivity]

theorem peak_lower (ha : normSq a = 1) (hc : cap a B) (hb : B^2 ≤ δ)
    (hu : δ ≤ 1/16) (hv : (1-δ)*B^2 ≤ normalizedError (moment a)) :
    π * √(2/π)*B*(1-318*δ) ≤ -windowIntegral (capScale a B) π := by
  have hB := cap_positive ha hc
  linarith only [windowIntegral_gap ha hc hb (by linarith : δ ≤ 1/4) hv,
    central_lower ha hc (hb.trans hu),mul_le_mul_of_nonneg_left hb
    (show 0 ≤ π*√(2/π)*B by positivity)]

end SmallCaps


import SmallCaps.InverseModulated

noncomputable section
namespace SmallCaps.QI
open Real Finset Filter Topology MeasureTheory
variable {n k j m : ℕ} {x y z t a b r h s u v B c : ℝ} {o : Bool} {A d e w : Vec n} {p : Fin n → ℤ}

theorem modulation_bound (hs : 0 < s) (hs' : s ≤ 1) (hu : s*|u| ≤ 2) (y : ℝ) :
    (1+|y|)*(s*(1-cos (u*y))) ≤ 4*|y| := by
  have h := abs_cos_sub_cos_le 0 (u*y)
  rw [cos_zero,zero_sub,abs_neg,abs_mul] at h
  have h₁ := mul_le_mul_of_nonneg_left ((le_abs_self _).trans h) hs.le
  have h₂ : s*(1-cos (u*y)) ≤ 2 := by
    linarith only [hs',mul_le_mul_of_nonneg_left (neg_one_le_cos (u*y)) hs.le]
  linarith only [h₁,mul_le_mul_of_nonneg_left h₂ (abs_nonneg y),
    mul_le_mul_of_nonneg_right hu (abs_nonneg y)]

theorem modulation_test (hs : 0 < s) (hs' : s ≤ 1) (hu : s*|u| ≤ 2) (y : ℝ) :
    s*(test π y - test π y*cos (u*y)) ≤ 120*gap false y := by
  by_cases hy : y = 0
  · simpa [hy] using (show 0 ≤ 120*gap false 0 from mul_nonneg (by norm_num) (gap_nonneg _ _))
  have h1 := (contact false y).1
  simp only [denom,Bool.false_eq_true,if_false,osc,sign,one_mul] at h1
  have h2 := mul_le_mul_of_nonneg_right h1 (mul_nonneg hs.le (sub_nonneg.mpr (cos_le_one (u*y))))
  have h3 := mul_le_mul_of_nonneg_left (modulation_bound hs hs' hu y)
    (mul_nonneg (abs_nonneg y) (gap_nonneg false y))
  have h4 := mul_le_mul_of_nonneg_right (show 1 ≤ π by linarith [pi_gt_three])
    (mul_nonneg (sq_nonneg y) (gap_nonneg false y))
  rw [← mul_one_sub,test_eval pi_pos hy,div_mul_eq_mul_div,← mul_div_assoc,
    div_le_iff₀ (mul_pos pi_pos (sq_pos_of_ne_zero hy))]
  linarith only [h2,h3,h4,congrArg (· * gap false y) (sq_abs y)]


theorem modulation_gap (hp : phaseParity false p) (hs : 0 < s) (hs' : s ≤ 1)
    (hu : s*|π*k*a| ≤ 2) (d : Vec n) :
    s*(average d π 0-modAvg d (fun i => π*k*dev d p a i) π) ≤ 120*defect false d := by
  rw [average_zero,modAvg_eq,← E_sub,← E_mul,defect,← E_mul]
  apply E_le
  intro x
  rw [dev_mod hp]
  exact modulation_test hs hs' hu _

theorem Located.linear (h : Located false d p a B) (H : Row d B) :
    √(normSq (dev d p a)) ≤ 1000000000000*loss false d B := by
  let e := dev d p a
  let s := √(normSq e)
  have hs : s ≤ 1 := by linarith only [show s ≤ 1/10 from h.tiny]
  change s ≤ _
  rcases (sqrt_nonneg (normSq e)).eq_or_lt with hz|hz
  · linarith only [show 0 = s from hz,H.pos,H.paid false]
  obtain ⟨k,h₁,h₂⟩ := select_multiple hz h.tiny
  let w := fun i => π*k*e i
  have hw : normSq w = (π*k*s)^2 := by
    rw [scaled_norm,mul_pow (π*k) s,show s^2=normSq e from sq_sqrt (nn e)]
  have hw₁ : 1/4 ≤ normSq w := by
    rw [hw]
    linarith only [pow_le_pow_left₀ (by norm_num) h₁ 2]
  have hw₂ : normSq w ≤ 1 := by rw [hw]; exact pow_le_one₀ (by positivity) h₂
  have hu : s*|π*k*a| ≤ 2 := by
    have ha := h.bounds
    have hp : 0 < a := by linarith only [ha.1]
    rw [abs_of_nonneg (by positivity)]
    linarith only [mul_le_mul h₂ ha.2 hp.le zero_le_one]
  have h3 : s*(average d π 0 - modAvg d w π) ≤ 120*defect false d :=
    modulation_gap h.good hz hs hu d
  have h4 := H.shifted_upper hw₂ hw₁ (scaled_orth h.perp (π*k))
  have h5 := H.central_average (Or.inr rfl)
  have h6 : B/5 ≤ average d π 0 - modAvg d w π + 120000000000*B^2 := by
    linarith only [h4,h5,mul_le_mul_of_nonneg_left mass_lo H.pos.le]
  apply le_of_mul_le_mul_left _ H.pos
  unfold loss
  linarith only [h3,mul_le_mul_of_nonneg_left h6 (show 0 ≤ s from hz.le),
    mul_le_mul_of_nonneg_right hs (sq_nonneg B),mul_div_cancel₀ (defect false d) H.pos.ne',
    sq_nonneg B,defect_nonneg false d]

end SmallCaps.QI


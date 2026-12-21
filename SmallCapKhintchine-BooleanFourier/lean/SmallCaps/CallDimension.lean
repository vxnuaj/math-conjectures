import SmallCaps.CallRates

noncomputable section
namespace SmallCaps.Tilt
open Real Finset MeasureTheory
variable {n : ℕ} {a : Vec n} {t v x b r z : ℝ}


def equalRow (n : ℕ) : Vec n := fun _ => 1 / √(n:ℝ)

theorem equalRow_unit (hn : 0 < n) : normSq (equalRow n) = 1 := by
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  simp only [normSq,equalRow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    div_pow,sq_sqrt hp.le,one_pow]
  field_simp

theorem equalRow_fourth (hn : 0 < n) : fourth (equalRow n) = 1/(n:ℝ) := by
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  simp only [fourth,equalRow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    div_pow,one_pow,show √(n:ℝ)^4 = (n:ℝ)^2 by rw [show (4:ℕ)=2*2 by rfl,pow_mul,sq_sqrt hp.le]]
  field_simp

theorem unit_size (ha : normSq a = 1) : 0 < n := by
  by_contra! h
  have : n = 0 := Nat.eq_zero_of_le_zero h
  subst n
  simp [normSq] at ha

theorem fourth_floor (ha : normSq a = 1) (t : ℝ) :
    t^4 / n ≤ t^4 * fourth a := by
  rw [div_le_iff₀ (Nat.cast_pos.mpr (unit_size ha) : 0 < (n:ℝ))]
  linarith only [mul_le_mul_of_nonneg_left (fourth_size ha) (show 0 ≤ t^4 by positivity)]

theorem dimension_loss (ha : normSq a = 1) (ht : 263/60 ≤ t) :
    min 1 (t^4/n)/16000 * normalCall t ≤ normalCall t - call a t := by
  have hn := normalCall_pos (show 4 ≤ t by linarith only [ht])
  apply le_trans _ (gap_lower ha ht)
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (min_le_min le_rfl (fourth_floor ha t)) (by norm_num)) hn.le

theorem sharp_order (hn : 0 < n) (ht : 263/60 ≤ t) :
    (∀ a : Vec n, normSq a = 1 →
      min 1 (t^4/n)/16000 ≤ 1 - call a t/normalCall t) ∧
    (normSq (equalRow n) = 1 ∧
      1 - call (equalRow n) t/normalCall t ≤ 7/6 * min 1 (t^4/n)) := by
  refine ⟨fun a ha => le_trans ?_ (call_stability ha ht).1,
    equalRow_unit hn,?_⟩
  · exact div_le_div_of_nonneg_right (min_le_min le_rfl (fourth_floor ha t)) (by norm_num)
  have h := (call_stability (equalRow_unit hn) ht).2
  rwa [equalRow_fourth hn,mul_one_div] at h

theorem density_support (a : Vec n) {f : Cube n → ℝ} (hf : ∀ x, f x ∈ Set.Icc 0 1) (t : ℝ) :
    E (fun x => f x * lin a x) ≤ t * E f + call a t := by
  rw [call,← E_mul,← E_add]
  apply E_le
  intro x
  rcases le_total t (lin a x) with h|h
  · linarith only [le_max_left (lin a x-t) 0,mul_nonneg (sub_nonneg.mpr (hf x).2) (sub_nonneg.mpr h)]
  linarith only [le_max_right (lin a x-t) 0,mul_nonneg (hf x).1 (sub_nonneg.mpr h)]

theorem density_direction {f : Cube n → ℝ} (hf : ∀ x, f x ∈ Set.Icc 0 1)
    (hw : 0 < W f) (ht : 263/60 ≤ t) (hp : E f = (1-response t)/2) :
    √(W f) + min 1 (t^4 * fourth (direction f))/16000 * normalCall t ≤ φ t := by
  obtain ⟨ha,he⟩ := normalize hw
  have hu := density_support (direction f) hf t
  rw [he,hp] at hu
  have he' : normalCall t = φ t - t * ((1-response t)/2) :=
    normal_call (by linarith only [ht])
  linarith only [he',hu,gap_lower ha ht]

theorem density_bound {f : Cube n → ℝ} (hf : ∀ x, f x ∈ Set.Icc 0 1)
    (ht : 263/60 ≤ t) (hp : E f = (1-response t)/2) :
    √(W f) + min 1 (t^4/n)/16000 * normalCall t ≤ φ t := by
  have hn := normalCall_pos (show 4 ≤ t by linarith only [ht])
  rcases lt_or_ge 0 (W f) with hw|hw
  · apply le_trans _ (density_direction hf hw ht hp)
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (min_le_min le_rfl (fourth_floor (normalize hw).1 t)) (by norm_num)) hn.le)
  rw [Real.sqrt_eq_zero_of_nonpos hw,zero_add]
  apply le_trans (b := normalCall t)
  · exact mul_le_of_le_one_left hn.le (by linarith only [min_le_left (1:ℝ) (t^4/n)])
  have ht' : 0 ≤ t := by linarith only [ht]
  rw [normalCall,normal_call ht']
  exact sub_le_self _ (mul_nonneg ht' (by linarith only [response_lt t]))

end SmallCaps.Tilt


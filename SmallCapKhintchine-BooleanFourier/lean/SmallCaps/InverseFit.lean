import SmallCaps.InverseCalibration

noncomputable section
namespace SmallCaps.QI
open Real Finset Filter Topology MeasureTheory
variable {n k j m : ℕ} {x y z t a b r h s u v B c : ℝ} {o : Bool} {A d e w : Vec n} {p : Fin n → ℤ}

/-! Align an arbitrary row to a nearby walk of the prescribed parity. -/
theorem width (o : Bool) (ha : 0 < a) (hu : a ≤ 1) :
    ∃ k : ℕ, parity o k ∧ 1 ≤ (k:ℝ)*a ∧ k*a ≤ 1+2*a := by
  cases o
  · let x := (1/a)/2
    refine ⟨2*⌈x⌉₊,show Even _ from ⟨⌈x⌉₊,by omega⟩,?_⟩
    push_cast
    have h₁ := Nat.le_ceil x
    have h₂ := Nat.ceil_lt_add_one (show 0 ≤ x by unfold x; positivity)
    unfold x at h₁ h₂
    constructor
    · rw [← div_le_iff₀ ha]; linarith only [h₁]
    rw [← le_div_iff₀ ha,add_div,mul_div_cancel_right₀ _ ha.ne']
    linarith only [h₂]
  have hh := odd_cap_width (sqrt_pos_of_pos ha) (by rwa [sq_sqrt ha.le])
  rw [sq_sqrt ha.le] at hh
  exact hh

structure Fit (A : Vec n) (o : Bool) (B : ℝ) (d : Vec n) : Prop where
  row : Row d B
  unit : normSq A = 1
  scaled : ∀ i, B*d i = |A i|
  matchWidth : ∃ k, parity o k ∧ B^2*k = 1

theorem choose_scale (o : Bool) (hn : normSq A = 1) (hu : fourth A ≤ 1/10000) :
    ∃ B d, Fit A o B d := by
  have hq := fourth_pos hn
  obtain ⟨k,hk,hl,hh⟩ := width o hq (by linarith)
  have hn' : 0 < (k:ℝ) := pos_of_mul_pos_left (zero_lt_one.trans_le hl) hq.le
  let B := 1/√(k:ℝ)
  have hb : 0 < B := by unfold B; positivity
  have he : B^2 = 1/(k:ℝ) := by unfold B; rw [div_pow,sq_sqrt hn'.le,one_pow]
  have h1 : B^2*k = 1 := by rw [he]; field_simp
  have h2 : B^2 ≤ fourth A := by rw [he,div_le_iff₀ hn',mul_comm]; exact hl
  have h3 : B ≤ 1/100 := le_of_sq_le_sq (by linarith only [hu,h2]) (by norm_num)
  have h4 : fourth A ≤ 2*B^2 := by
    rw [he,← mul_div_assoc,le_div_iff₀ hn']
    linarith only [hu,hh]
  have h5 : fourth A ≤ B^2+4*B^4 := by
    have hh' := mul_le_mul_of_nonneg_left hh (sq_nonneg B)
    rw [← mul_assoc,h1] at hh'
    linarith only [hh',mul_le_mul_of_nonneg_left h4 (sq_nonneg B)]
  let d := fun i => |A i|/B
  have h6 : normSq d = 1/B^2 := by
    simp only [normSq,d,div_pow,sq_abs,← sum_div]
    rw [show ∑ i, A i^2 = 1 from hn]
  have h7 : fourth d = fourth A/B^4 := by
    simp only [fourth,d,div_pow,Even.pow_abs (show Even 4 by decide),← sum_div]
  have h8 : normSq d*B^4 = B^2 := by rw [h6]; field_simp
  refine ⟨B,d,⟨hb,h3,?_,?_,?_⟩,hn,fun i => mul_div_cancel₀ _ hb.ne',k,hk,h1⟩
  · rw [h6]; field_simp
  · rw [h7,le_div_iff₀ (by positivity),h8]
    exact h2
  rw [h7,div_le_iff₀ (by positivity),add_mul,h8]
  exact h5

theorem Fit.four (H : Fit A o B d) : fourth A = B^4*fourth d := by
  unfold fourth
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  rw [← mul_pow,H.scaled,Even.pow_abs (show Even 4 by decide)]

theorem Fit.mass (H : Fit A o B d) :
    B^2 ≤ fourth A ∧ fourth A ≤ B^2+4*B^4 ∧ fourth A ≤ 2*B^2 := by
  have he := congrArg (B^2*·) H.row.unit
  rw [H.four]
  exact ⟨by linarith only [he,mul_le_mul_of_nonneg_left H.row.low (by positivity : 0 ≤ B^4)],
    by linarith only [he,mul_le_mul_of_nonneg_left H.row.high (by positivity : 0 ≤ B^4)],
    by linarith only [mul_le_mul_of_nonneg_left H.row.four (sq_nonneg B)]⟩

theorem Fit.first (H : Fit A o B d) : B*moment d = moment A := by
  have he (x : Cube n) : B*lin d x = lin A (reflect A x) := by
    unfold lin
    simp only [mul_sum,← mul_assoc,H.scaled,X_reflect,mul_comm (A _) (sg _),sg_mul]
  rw [moment,moment,← E_mul]
  conv_lhs => arg 1; ext x; rw [← abs_of_pos H.row.pos,← abs_mul,he]
  unfold E
  rw [Equiv.sum_comp (reflect A) (fun x => |lin A x|)]


theorem Fit.B_le (H : Fit A o B d) : B ≤ √(fourth A) := le_sqrt_of_sq_le H.mass.1

theorem endpoint_identity (hn : normSq A = 1) (o : Bool) :
    c₀/4*fourth A*endpointGap o A = sign o*(moment A-c₀)+c₀/4*fourth A := by
  have hp := fourth_pos hn
  have hc := c_bounds.2.2
  change c₀/4*fourth A*(1+sign o*(4*(moment A/c₀-1)/fourth A)) = _
  field_simp
  ring

/-- Uniform calibration of the expectation of the interpolation error. -/
theorem Fit.gap_scale (H : Fit A o B d) :
    |B*defect o d-c₀/4*fourth A*endpointGap o A| ≤ 6000000000000*B^3 := by
  obtain ⟨k,ho,hk⟩ := H.matchWidth
  have hh := mean_scale H.row ho hk
  have hp := H.row.pos
  have he : B*defect o d-c₀/4*fourth A*endpointGap o A =
      -sign o*(B*mean o d-c₀*(1-sign o*B^2/4)) - c₀/4*(fourth A-B^2) := by
    rw [defect_eq,endpoint_identity H.unit,← H.first]
    linarith only [congrArg (· * (c₀*B^2)) (sign_sq o)]
  rw [he]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_neg,abs_sign,one_mul,abs_mul,abs_of_nonneg
    (show 0 ≤ c₀/4 by linarith only [c_half]),abs_of_nonneg (sub_nonneg.mpr H.mass.1)]
  linarith only [hh,H.mass.2.1,mul_le_mul_of_nonneg_right c_bounds.2.1
    (sub_nonneg.mpr H.mass.1),mul_le_mul_of_nonneg_left H.row.one (pow_nonneg hp.le 3),
    pow_pos hp 3]

end SmallCaps.QI


import SmallCaps.InverseWalk

noncomputable section
namespace SmallCaps.QI
open Real Finset Filter Topology MeasureTheory
variable {n k j m : ℕ} {x y z t a b r h s u v B c : ℝ} {o : Bool} {d e w : Vec n}

theorem c_half : 1/2 ≤ c₀ := by
  nlinarith only [c_bounds.1,c_bounds.2.2]

theorem c_sq_le : c₀^2 ≤ 1 := pow_le_one₀ c_bounds.2.2.le c_bounds.2.1

theorem even_scale (ho : Even k) (hk : 0 < k) :
    |(k:ℝ)*SmallCaps.u (k+1)^2-c₀^2*(1-(1/k)/2)| ≤ 2*(1/(k:ℝ))^2 := by
  let v := 1/((k:ℝ)+1)
  let z := 1/(k:ℝ)
  have hp : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
  have h1 : 0 ≤ v := by unfold v; positivity
  have h2 : v ≤ z := by unfold v z; gcongr; linarith
  have h3 : z-v ≤ z^2 := by unfold v z; field_simp; linarith
  have h4 : v^2 ≤ z^2 := pow_le_pow_left₀ h1 h2 _
  have h5 : v ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hh : Odd (k+1) := by obtain ⟨r,rfl⟩ := ho; exact ⟨r,by omega⟩
  have he : (k:ℝ)*SmallCaps.u (k+1)^2 = (1-v)*V (k+1) := by
    rw [V_formula]
    unfold v
    push_cast
    field_simp
    ring
  have hl := (V_enclosure hh).1
  have hu := (V_enclosure hh).2.1
  push_cast at hl hu
  change c₀^2*(1+v/2) ≤ V (k+1) at hl
  change V (k+1) ≤ c₀^2*(1+v/2+v^2) at hu
  have h6 : c₀^2*v^2 ≤ z^2 :=
    (mul_le_of_le_one_left (sq_nonneg _) c_sq_le).trans h4
  rw [he]
  change |(1-v)*V (k+1)-c₀^2*(1-z/2)| ≤ 2*z^2
  rw [abs_le]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr h5),h6,
      mul_le_mul_of_nonneg_left h2 (sq_nonneg c₀),sq_nonneg z]
  have h7 := mul_le_mul_of_nonneg_left h3 (sq_nonneg c₀)
  linarith only [mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr h5),h6,h7,
    mul_le_mul_of_nonneg_right c_sq_le (sq_nonneg z),show 0 ≤ c₀^2*v^3 by positivity,
    sq_nonneg z]

theorem odd_scale (ho : Odd k) :
    |(k:ℝ)*SmallCaps.u k^2-c₀^2*(1+(1/k)/2)| ≤ 2*(1/(k:ℝ))^2 := by
  rw [← V_formula,abs_of_nonneg (sub_nonneg.mpr (V_enclosure ho).1)]
  linarith only [(V_enclosure ho).2.1,mul_le_mul_of_nonneg_right c_sq_le (sq_nonneg (1/(k:ℝ))),
    sq_nonneg (1/(k:ℝ))]

theorem walk_sq (ho : parity o k) (hk : B^2*k = 1) :
    |(B*mean o (ones k))^2-c₀^2*(1-sign o*B^2/2)| ≤ 2*B^4 := by
  have h0 : 0 < k := Nat.pos_of_ne_zero fun h => by simp [h] at hk
  have he : 1/(k:ℝ) = B^2 := (div_eq_iff (by positivity)).mpr hk.symm
  have hh (x : ℝ) : (B*(k*x))^2 = k*x^2 := by
    linarith only [congrArg (· * ((k:ℝ)*x^2)) hk]
  rw [mean_ones ho]
  cases o
  · have hu := even_scale (show Even k from ho) h0
    rw [even_mean (show Even k from ho),hh]
    rw [he] at hu
    simpa only [sign,Bool.false_eq_true,if_false,one_mul,← pow_mul] using hu
  have hu := odd_scale (show Odd k from ho)
  rw [walk_mean (show Odd k from ho),hh]
  rw [he] at hu
  simpa only [sign,if_true,neg_one_mul,neg_div,sub_neg_eq_add,← pow_mul] using hu


theorem walk_linear (ho : parity o k) (hb : 0 < B) (hu : B ≤ 1) (hk : B^2*k = 1) :
    |B*mean o (ones k)-c₀*(1-sign o*B^2/4)| ≤ 12*B^4 := by
  have hp : 0 ≤ mean o (ones k) := by
    rw [mean_ones ho,← E_const k 0]
    exact E_le fun _ => abs_nonneg _
  have h1 : 1/4 ≤ c₀*(1-sign o*B^2/4) := by
    have ht : sign o * B^2 ≤ 1 := by
      apply le_trans (le_abs_self _)
      rw [abs_mul,abs_sign,one_mul,abs_of_nonneg (sq_nonneg _)]
      exact pow_le_one₀ hb.le hu
    exact le_trans (by norm_num) (mul_le_mul c_half (by linarith : 1/2 ≤ 1-sign o*B^2/4)
      (by linarith) c_bounds.2.2.le)
  have h2 : 1/4 ≤ B*mean o (ones k)+c₀*(1-sign o*B^2/4) :=
    h1.trans (le_add_of_nonneg_left (mul_nonneg hb.le hp))
  have h3 := (abs_le.mp (walk_sq ho hk))
  have h4 : (c₀*(1-sign o*B^2/4))^2 = c₀^2*(1-sign o*B^2/2)+c₀^2*B^4/16 := by
    rw [mul_pow,sub_sq,div_pow,mul_pow,sign_sq]
    ring
  have hh : |(B*mean o (ones k))^2 - (c₀*(1-sign o*B^2/4))^2| ≤ 3*B^4 := by
    rw [abs_le]
    constructor <;> linarith only [h3.1,h3.2,h4,
      mul_le_mul_of_nonneg_right c_sq_le (show 0 ≤ B^4 by positivity),
      show 0 ≤ c₀^2*B^4 by positivity,show 0 ≤ B^4 by positivity]
  rw [sq_sub_sq,abs_mul,abs_of_pos (by linarith only [h2] :
      0 < B*mean o (ones k)+c₀*(1-sign o*B^2/4))] at hh
  linarith only [hh,mul_le_mul_of_nonneg_right h2
    (abs_nonneg (B*mean o (ones k)-c₀*(1-sign o*B^2/4)))]

theorem ones_row (hb : 0 < B) (hu : B ≤ 1/100) (hk : B^2*k = 1) :
    Row (ones k) B := by
  refine ⟨hb,hu,?_,?_,?_⟩ <;> simp [ones,normSq,fourth,hk]

theorem mean_scale (H : Row d B) (ho : parity o k) (hk : B^2*k = 1) :
    |B*mean o d-c₀*(1-sign o*B^2/4)| ≤ 5000000000000*B^3 := by
  have hp := H.pos
  apply (abs_sub_le _ (B*mean o (ones k)) _).trans
  rw [← mul_sub,abs_mul,abs_of_pos hp]
  linarith only [walk_linear ho hp H.one hk,mul_le_mul_of_nonneg_left
    (mean_compare o H (ones_row hp H.small hk)) hp.le,
    mul_le_mul_of_nonneg_left H.one (pow_nonneg hp.le 3),pow_pos hp 3]

end SmallCaps.QI


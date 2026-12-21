import SmallCaps.GridRaw

noncomputable section
namespace SmallCaps.Grid
open Real Finset Filter Topology MeasureTheory
variable {n k j m l : ℕ} {x y z t a b r h s u v B c : ℝ} {o : Bool} {f g : ℝ → ℝ} {A d e w : Vec n} {i : Fin n} {p : Fin n → ℤ}
variable {β : Fin n → ℕ} {S T : Finset (Fin n)}
open Asymptotics

variable {ι : Type*} {F : Filter ι} {N : ι → ℕ}
    {bq : (i : ι) → Fin (N i) → ℕ} {W : (i : ι) → Vec (N i)}
variable {aₙ rₙ tₙ yₙ zₙ : ι → ℝ} {D : (i : ι) → Vec (N i)}

/-! The discreteness of p makes the linear error of the fourth
moment proportional to the fourth excess itself. -/
theorem charge_control (j : ℕ) :
    |(j:ℝ)^3-(j:ℝ)| ≤ charge j := by
  rcases j with _|j
  · norm_num [charge]
  have h : (1:ℝ) ≤ j.succ := by exact_mod_cast (Nat.succ_pos _)
  have he : 0 ≤ (j.succ:ℝ)^3-(j.succ:ℝ) :=
    sub_nonneg.mpr (le_self_pow₀ h (by decide))
  rw [abs_of_nonneg he]
  unfold charge
  linarith only [mul_le_mul_of_nonneg_left h he]

theorem scalar_fourth (j : ℕ) (hz : |z| ≤ a) (ha : a ≤ 1) :
    |((j:ℝ)+z)^4-(j:ℝ)^4-4*((j:ℝ)*z)| ≤
      4*a*charge j+(8*(j:ℝ)^2+3)*z^2 := by
  have h1 := pow_le_pow_left₀ (abs_nonneg z) (hz.trans ha) 2
  rw [sq_abs] at h1
  rw [show ((j:ℝ)+z)^4-(j:ℝ)^4-4*((j:ℝ)*z) =
    4*z*((j:ℝ)^3-j)+((2*j+z)^2+2*j^2)*z^2 by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 4),
    abs_of_nonneg (by positivity : 0 ≤ ((2*j+z)^2+2*j^2)*z^2)]
  exact add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left hz (by norm_num))
    (charge_control j) (abs_nonneg _) (mul_nonneg (by norm_num) ((abs_nonneg _).trans hz)))
    (mul_le_mul_of_nonneg_right (by linarith only [sq_nonneg ((j:ℝ)-z),h1]) (sq_nonneg _))

theorem fourth_control (hw : normSq w ≤ 1) (he : QI.orth (coeffs β) w)
    (ha : 0 ≤ a) (hb : a ≤ 1) (hm : ∀ i, coeffs β i^2 ≤ B) (hB : 0 ≤ B) :
    |fourth (addRow β a w)-fourth (coeffs β)| ≤ 4*a*H β+(8*B+3)*a^2 := by
  have ho : ∑ i, 4*(coeffs β i*(a*w i))=0 := by
    rw [← mul_sum,show ∑ i, coeffs β i*(a*w i)=0 from QI.scaled_orth he a,mul_zero]
  have h1 : normSq (fun i => a*w i) ≤ a^2 := by
    rw [QI.scaled_norm]; exact mul_le_of_le_one_right (sq_nonneg _) hw
  apply le_trans _ (add_le_add (le_refl (4*a*H β)) (mul_le_mul_of_nonneg_left h1
    (show 0 ≤ 8*B+3 by positivity)))
  rw [← sub_zero (fourth _-fourth _),← ho,fourth,fourth,← sum_sub_distrib,← sum_sub_distrib,
    H,excess,normSq,mul_sum,mul_sum,← sum_add_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i _
  have h2 : |a*w i| ≤ a := by
    rw [abs_mul,abs_of_nonneg ha]
    exact mul_le_of_le_one_right ha (unit_coord hw _)
  apply le_trans (scalar_fourth (β i) h2 hb)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (add_le_add (mul_le_mul_of_nonneg_left (hm i) (by norm_num)) le_rfl) (sq_nonneg _))

def additiveQ (β : Fin n → ℕ) (a : ℝ) (w : Vec n) := fourth (addRow β a w)/size β

theorem additive_bound (hk : 0 < size β) (hw : normSq w ≤ 1) (he : QI.orth (coeffs β) w)
    (ha : 0 ≤ a) (hb : a ≤ 1) (hm : ∀ i, coeffs β i^2 ≤ B) (hB : 0 ≤ B) :
    |additiveQ β a w-1-theta β| ≤ 4*a*theta β+((8*B+3)/size β)*a^2 := by
  have hn : 0 < (size β:ℝ) := by positivity
  rw [show additiveQ β a w-1-theta β = (fourth (addRow β a w)-fourth (coeffs β))/size β by
    unfold additiveQ theta
    rw [H_eq]
    field_simp
    ring,abs_div,abs_of_pos hn,div_le_iff₀ hn,theta]
  apply le_trans (fourth_control hw he ha hb hm hB)
  apply le_of_eq
  field_simp


theorem theta_force (hk : 0 < size β) (hw : normSq w ≤ 1) (he : QI.orth (coeffs β) w)
    (ha : 0 ≤ a) (hb : a ≤ 1/8) :
    theta β ≤ 2*(additiveQ β a w-1+11*a^2) := by
  have h1 : (1:ℝ) ≤ size β := by exact_mod_cast hk
  have hm (i) : coeffs β i^2 ≤ size β := by
    rw [← size_norm]
    exact single_le_sum (f := fun j => coeffs β j^2) (fun _ _ => sq_nonneg _) (mem_univ i)
  have hh := additive_bound hk hw he ha (by linarith only [hb]) hm (by positivity)
  have hn : (8*(size β:ℝ)+3)/size β ≤ 11 :=
    (div_le_iff₀ (by positivity)).mpr (by linarith only [h1])
  linarith only [(abs_le.mp hh).1,mul_le_mul_of_nonneg_right hn (sq_nonneg a),
    mul_le_mul_of_nonneg_right hb (theta_nn β)]

theorem fourth_small (hk : 0 < size β) (ht : theta β ≤ 1)
    (hw : normSq w ≤ 1) (he : QI.orth (coeffs β) w) (ha : 0 ≤ a) (hb : a ≤ 1)
    (o : Bool) :
    |additiveQ β a w-1-theta β| ≤ (4*a+19/√(size β:ℝ))*scale o β a := by
  have h1 : (1:ℝ) ≤ size β := by exact_mod_cast hk
  have hs := one_le_sqrt.mpr h1
  have hm (i) : coeffs β i^2 ≤ 2*√(size β:ℝ) := by
    have hh := single_le_sum (f := fun j => coeffs β j^4) (fun _ _ => by positivity)
      (mem_univ i)
    change coeffs β i^4 ≤ fourth (coeffs β) at hh
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_sqrt (by positivity)]
    rw [theta,div_le_iff₀ (by positivity),H_eq] at ht
    linarith only [ht,hh,h1]
  apply le_trans (additive_bound hk hw he ha hb hm (by positivity))
  rw [add_mul]
  apply add_le_add (mul_le_mul_of_nonneg_left (scale_low _ _ ha) (by positivity))
  apply mul_le_mul _ (scale_sq _ _ ha hb) (sq_nonneg _) (by positivity)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [sq_sqrt (Nat.cast_nonneg (α := ℝ) (size β)),
    mul_le_mul_of_nonneg_right hs (sqrt_nonneg (size β:ℝ))]

theorem Regime.additive (Hr : Regime o bq aₙ W F) (o' : Bool) :
    (fun i => additiveQ (bq i) (aₙ i) (W i)-1-theta (bq i))
      =o[F] (fun i => scale o' (bq i) (aₙ i)) := by
  have h := (Hr.small.const_mul 4).add ((tendsto_const_nhds (x := (19:ℝ))).div_atTop
    (tendsto_sqrt_atTop.comp Hr.top))
  rw [mul_zero,zero_add] at h
  apply minor h
  filter_upwards [Hr.pos,Hr.load,Hr.unit,Hr.ortho,Hr.nn,Hr.small.eventually_le_const zero_lt_one]
    with i hk ht hw he ha hb
  exact fourth_small hk ht hw he ha hb o'

end SmallCaps.Grid


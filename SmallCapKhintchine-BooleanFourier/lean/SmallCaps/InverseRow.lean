import SmallCaps.InverseTaylor

noncomputable section
namespace SmallCaps.QI
open Real Finset Filter Topology MeasureTheory
variable {n k j m : ℕ} {x y z t a b r h s u v B c : ℝ} {o : Bool} {d e w : Vec n}

/-! Use the exact variance of a walk at the chosen parity.
The dimension n is unrelated to the walk length. -/
structure Row (d : Vec n) (B : ℝ) : Prop where
  pos : 0 < B
  small : B ≤ 1/100
  unit : B^2*normSq d = 1
  low : normSq d ≤ fourth d
  high : fourth d ≤ normSq d+4

theorem Row.one (H : Row d B) : B ≤ 1 := by linarith only [H.small]

theorem Row.mass (H : Row d B) : normSq d = 1/B^2 :=
  (eq_div_iff (sq_pos_of_pos H.pos).ne').mpr ((mul_comm _ _).trans H.unit)

theorem Row.size (H : Row d B) : 1 ≤ normSq d := by
  rw [H.mass,one_le_div (sq_pos_of_pos H.pos)]
  exact pow_le_one₀ H.pos.le H.one

theorem Row.four (H : Row d B) : B^2*fourth d ≤ 2 := by
  have hh := pow_le_pow_left₀ H.pos.le H.small 2
  linarith only [hh,H.unit,mul_le_mul_of_nonneg_left H.high (sq_nonneg B)]

theorem Row.high2 (H : Row d B) : fourth d ≤ 2*normSq d := by
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos H.pos)
  linarith only [H.unit,H.four]

theorem Row.single (H : Row d B) (i : Fin n) : B*(d i)^2 ≤ 2 := by
  apply le_of_sq_le_sq _ (by norm_num)
  have h : (d i)^4 ≤ fourth d :=
    single_le_sum (f := fun j => d j^4) (fun j _ => by positivity) (mem_univ _)
  linarith only [H.four,mul_le_mul_of_nonneg_left h (sq_nonneg B)]

theorem Row.coord (H : Row d B) (i : Fin n) : √B * |d i| ≤ 2 := by
  apply le_of_sq_le_sq _ (by norm_num)
  rw [mul_pow,sq_abs,sq_sqrt H.pos.le]
  linarith only [H.single i]

theorem Row.six (H : Row d B) : B^3*(∑ i, (d i)^6) ≤ 4 := by
  have hh : B*(∑ i, (d i)^6) ≤ 2*fourth d := by
    rw [fourth,mul_sum,mul_sum]
    apply sum_le_sum
    intro i _
    linarith only [mul_le_mul_of_nonneg_right (H.single i) (by positivity : 0 ≤ d i^4)]
  linarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg B),H.four]

def diss (d : Vec n) (t : ℝ) := ∑ i, (sin (d i*t))^2

theorem diss_sum (d : Vec n) (t : ℝ) : (∑ i, damp (d i*t)) = -(diss d t/2) := by
  simp [diss,damp,sum_neg_distrib,sum_div]

theorem signed_prod (d : Vec n) (t : ℝ) : cubeCos d t = ∏ i, cos (d i*t) := by
  rw [cubeCos_prod]
  apply prod_congr rfl
  intro i _
  rcases le_total 0 (d i) with h|h
  · rw [abs_of_nonneg h]
  rw [abs_of_nonpos h,neg_mul,cos_neg]

theorem cos_decay (d : Vec n) (t : ℝ) : |cubeCos d t| ≤ exp (-(diss d t/2)) := by
  rw [signed_prod,← diss_sum,exp_sum,abs_prod]
  exact prod_le_prod (fun _ _ => abs_nonneg _) (fun _ _ => cos_damped _)

theorem diss_min (d : Vec n) (t : ℝ) :
    normSq d*t^2 - fourth d*t^4/3 ≤ diss d t := by
  unfold normSq fourth diss
  rw [sum_mul,sum_mul,sum_div,← sum_sub_distrib]
  apply sum_le_sum
  intro i _
  simpa only [mul_pow] using Tilt.sin_sq_lower (d i*t)

theorem Row.center (H : Row d B) (ht : |t| ≤ 1/2) :
    (t/B)^2/2 ≤ diss d t := by
  have hq : fourth d*t^2 ≤ normSq d/2 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) ht 2
    rw [sq_abs] at h
    linarith only [mul_le_mul H.high2 h (sq_nonneg _) (by linarith [H.size])]
  apply le_trans _ (diss_min d t)
  rw [div_pow,show t^2/B^2=normSq d*t^2 by rw [H.mass]; ring]
  linarith only [mul_le_mul_of_nonneg_right hq (sq_nonneg t),
    mul_nonneg (zero_le_one.trans H.size) (sq_nonneg t)]

theorem Row.central_decay (H : Row d B) (ht : |t| ≤ 1/2) :
    |cubeCos d t| ≤ exp (-((t/B)^2/4)) :=
  (cos_decay d t).trans (exp_le_exp.mpr (by linarith only [H.center ht]))

end SmallCaps.QI


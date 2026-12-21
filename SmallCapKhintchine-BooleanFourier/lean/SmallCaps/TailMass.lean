import SmallCaps.TailMaximum

noncomputable section
namespace SmallCaps.GV
open Real Finset MeasureTheory Filter Topology
variable {x y t v u α b : ℝ} {n : ℕ}
open SmallCaps.Tilt
open Complex (I)
variable {h : ℝ} {a : Vec n}

theorem fine_size (H : Band a t h) (hw : spacing t h ≤ 60) : t^2 * deficit a t ≤ 300 := by
  have hd := (band_range H hw).dsmall
  have ht := H.tpos
  rw [inv_pow,← div_eq_mul_inv,le_div_iff₀ (by positivity)] at hd
  linarith only [hd]

theorem fine_fourth (H : Band a t h) (hw : spacing t h ≤ 60) :
    t^6*fourth a ≤ 7500 := by
  have ht := H.tpos
  have hd : t^2*(t^2*lost a t) ≤ 3600 := by
    linarith only [fine_size H hw,mul_le_mul_of_nonneg_left (deficit_bound a t) (sq_nonneg t)]
  have hu : t^2*lost a t ≤ 1/12 := by
    apply le_of_mul_le_mul_left _ (pow_pos ht 2)
    linarith only [hd,show 1000000 ≤ t^2 by nlinarith only [H.large]]
  have hp := lost_nonneg a t
  linarith only [hd,mul_le_mul_of_nonneg_left (fourth_scale a t) (sq_nonneg t),
    mul_le_mul_of_nonneg_right hu (show 0 ≤ t^4*lost a t by positivity)]

theorem fine_coord (H : Band a t h) (hw : spacing t h ≤ 60) (i : Fin n) :
    t*(t*a i)^2 ≤ 90 := by
  have hi : a i^4 ≤ fourth a := single_le_sum (f := fun j => a j^4)
    (fun _ _ => by positivity) (mem_univ i)
  apply le_of_sq_le_sq _ (by norm_num)
  linarith only [fine_fourth H hw,mul_le_mul_of_nonneg_left hi (show 0 ≤ t^6 by positivity)]

theorem fine_loss (H : Band a t h) (hw : spacing t h ≤ 60) :
    t^5 * fourth a ≤ (12*t+288) * deficit a t := by
  have ht := H.tpos
  rw [fourth,deficit,mul_sum,mul_sum]
  apply sum_le_sum
  intro i _
  have hd := denom_pos (t*a i)
  have hm := loss_rational (t*a i)
  have hl := (div_le_iff₀ hd).mp hm
  have he : t*denom (t*a i) ≤ 12*t + 288 := by
    unfold denom
    linarith only [fine_coord H hw i]
  have hp : 0 ≤ loss (t*a i) := (show 0 ≤ (t*a i)^4/denom (t*a i) by positivity).trans hm
  linarith only [mul_le_mul_of_nonneg_right he hp,mul_le_mul_of_nonneg_left hl ht.le]

theorem fourth_gap (H : Band a t h) (hw : spacing t h ≤ 60) :
    |t^6*fourth a - spacing t h^2| ≤ 86400*t⁻¹ := by
  have ht := H.tpos
  have hf := fine_size H hw
  have hm : 12*t^2*deficit a t ≤ spacing t h^2 := by
    unfold spacing
    linarith only [mul_le_mul_of_nonneg_left H.lo (sq_nonneg t)]
  rw [← div_eq_mul_inv,le_div_iff₀ ht,show |t^6*fourth a - spacing t h^2| * t =
    |(t^6*fourth a - spacing t h^2)*t| by rw [abs_mul,abs_of_pos ht],abs_le]
  constructor
  · have hc := (band_range H hw).close
    have he : spacing t h^2 - 12*t^2*deficit a t ≤ 3456000*t⁻¹^4 := by
      have hi := mul_le_mul_of_nonneg_left hc (show 0 ≤ 12*t^2 by positivity)
      unfold cost at hi
      field_simp at hi ⊢
      linarith only [hi]
    have hu : 3456000*t⁻¹^4*t ≤ 86400 := by
      field_simp
      linarith only [pow_le_pow_right₀ (show 1 ≤ t by linarith only [H.large])
        (by decide : 1 ≤ 3),H.large]
    linarith only [mul_le_mul_of_nonneg_right he ht.le,hu,
      mul_le_mul_of_nonneg_left (deficit_fourth a t) (pow_pos ht 3).le]
  linarith only [mul_le_mul_of_nonneg_left (fine_loss H hw) (sq_nonneg t),hf,
    mul_le_mul_of_nonneg_right hm ht.le]

theorem mass_square (H : Band a t h) (hw : spacing t h ≤ 60) :
    (t^6*fourth a-36)^2 / 300000 ≤ (spacing t h-6)^2/24 + 50000*t⁻¹^2 := by
  have hp := (band_range H hw).wp
  have hu : (spacing t h+6)^2 ≤ 66^2 :=
    pow_le_pow_left₀ (by positivity) (by linarith only [hw]) 2
  have he := pow_le_pow_left₀ (abs_nonneg _) (fourth_gap H hw) 2
  rw [sq_abs] at he
  linarith only [he,mul_le_mul_of_nonneg_right hu (sq_nonneg (spacing t h-6)),
    sq_nonneg (t^6*fourth a - spacing t h^2 - (spacing t h^2-36)),
    sq_nonneg (spacing t h-6),sq_nonneg t⁻¹]

end SmallCaps.GV


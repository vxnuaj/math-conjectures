import SmallCaps.TailScale

noncomputable section
namespace SmallCaps.GV
open Real Finset MeasureTheory Filter Topology
variable {x y t v u α b : ℝ} {n : ℕ}
open SmallCaps.Tilt
open Complex (I)
variable {h : ℝ} {a : Vec n}
variable {p w d m s : ℝ}

theorem flat_lost (hn : 0 < n) (t : ℝ) :
    lost (equalRow n) t = tanh (t*(1/√n))^2 := by
  change (∑ i, equalRow n i^2 * tanh (t*(1/√n))^2) = _
  rw [← sum_mul,← normSq,equalRow_unit hn,one_mul]

theorem scaled_square (ht : 0 < t) (h : ℝ) :
    (t*h)^2 = (spacing t h)^2 * t⁻¹^4 := by
  unfold spacing
  field_simp

theorem flat_variance (hn : 0 < n) (ht : 0 < t) (hh : h = 1/√n) :
    (spacing t h)^2*t⁻¹^4 - (spacing t h)^4*t⁻¹^8 ≤ lost (equalRow n) t := by
  have he := variance_bound (t*h)
  unfold variance at he
  rw [flat_lost hn,← hh,show (spacing t h)^4*t⁻¹^8 = ((spacing t h)^2*t⁻¹^4)^2 by ring,
    ← scaled_square ht]
  linarith only [he,mul_le_mul_of_nonneg_left (tanh_le_square (t*h)) (sq_nonneg (t*h))]

theorem shift_upper (H : Range t⁻¹ (spacing t h) (deficit a t) (mills t)) (ht : 0 < t) :
    shift a t ≤ (spacing t h)^2/6*t⁻¹^4 := by
  have hd := H.du
  unfold cost at hd
  linarith only [shift_scaled a ht,mul_le_mul_of_nonneg_right hd (sq_nonneg t⁻¹)]

theorem shift_raw (a : Vec n) (ht : 0 < t) :
    lost a t / 2 - (4*deficit a t + 8*deficit a t^2)*t⁻¹^2 ≤ shift a t := by
  have hd := pow_le_pow_left₀ (drift_nonneg a t) (drift_upper a t) 2
  unfold shift curvature
  field_simp
  linarith only [hd,drift_upper a t]

theorem shift_lower (H : Range t⁻¹ (spacing t h) (deficit (equalRow n) t) (mills t))
    (ht : 0 < t) (hn : 0 < n) (hh : h = 1/√n) :
    (spacing t h)^2/6*t⁻¹^4-7200000*t⁻¹^6 ≤ shift (equalRow n) t := by
  apply le_trans _ (shift_raw _ ht)
  have hu := pow_le_pow_left₀ H.dp H.dsmall 2
  have hv := pow_le_pow_left₀ H.wp H.wb 4
  have hd := H.du
  unfold cost at hd
  linarith only [flat_variance hn ht hh,
    mul_le_mul_of_nonneg_right hd (sq_nonneg t⁻¹),
    mul_le_mul_of_nonneg_right hu (sq_nonneg t⁻¹),
    mul_le_mul_of_nonneg_right hv (show 0 ≤ t⁻¹^8 by positivity),
    H.powers (by decide : 6 ≤ 8)]

end SmallCaps.GV


import SmallCaps.TailTransfer

noncomputable section
namespace SmallCaps.GV
open Real Finset MeasureTheory Filter Topology
variable {x y t v u α b : ℝ} {n : ℕ}
open SmallCaps.Tilt
open Complex (I)
variable {h : ℝ} {a : Vec n}

theorem witness_band (ht : 1000 ≤ t) (H : Witness t x n) :
    Band (equalRow n) x (1/√n) := by
  have hx := ht.trans H.strict.le
  have hx' : 0 < x := by linarith only [hx]
  have hp : x⁻¹ ≤ 1/1000 := by rw [inv_le_iff_one_le_mul₀ hx']; linarith only [hx]
  have hn := H.pos
  have hw : 0 ≤ spacing x (1/√n) := by unfold spacing; positivity
  have hu : spacing x (1/√n) ≤ 60 := by
    linarith only [(abs_le.mp H.tuned).2,pow_le_pow_left₀ (inv_pos.mpr hx').le hp 2]
  apply band_flat hn hx
  apply (deficit_fourth _ _).trans
  rw [equalRow_fourth hn,show x^4 * (1/(n:ℝ))/12 = spacing x (1/√n)^2 * x⁻¹^2 /12 by
    rw [spacing,mul_pow,div_pow,sq_sqrt (by positivity)]; field_simp]
  linarith only [mul_le_mul (pow_le_pow_left₀ hw hu 2)
    (pow_le_pow_left₀ (inv_pos.mpr hx').le hp 2) (sq_nonneg _) (by norm_num)]

theorem lower_transfer (ht : 1000 ≤ t) (hx : t < x) (hd : x-t ≤ 1000*t⁻¹^6)
    (hl : optimum x⁻¹ - (fine+400000)*x⁻¹^5 ≤ rat a x) :
    optimum t⁻¹ - tailConst*t⁻¹^5 ≤ strictRat a t := by
  have ht' : 0 < t := by linarith only [ht]
  have hx' := ht'.trans hx
  have hp := tail_pos t
  have hq := tail_pos x
  have hf := fine_pos
  obtain ⟨hm,hn⟩ := normal_compare ht hx.le hd
  have hi : x⁻¹^5*gaussTail x ≤ t⁻¹^5*gaussTail t :=
    mul_le_mul (pow_le_pow_left₀ (inv_pos.mpr hx').le
      (by simpa only [one_div] using one_div_le_one_div_of_le ht' hx.le) 5) hm hq.le (by positivity)
  have he := mul_le_mul hn (optimum_small ht).2 (optimum_small ht).1 (by positivity)
  rw [rat,le_div_iff₀ hq] at hl
  rw [strictRat,le_div_iff₀ hp,tailConst]
  linarith only [hl,strict_shift a hx,he,
    mul_le_mul_of_nonneg_left hi (show 0 ≤ fine+400000 by positivity),
    mul_le_mul_of_nonneg_right (optimum_move ht hx.le hd) hq.le,
    mul_le_mul_of_nonneg_left hm (show 0 ≤ t⁻¹^5 by positivity),show 0 ≤ t⁻¹^5*gaussTail t by positivity]

theorem tail_lower (ht : 1000 ≤ t) :
    ∃ n : ℕ, 0 < n ∧ |(n:ℝ)-t^6/36| ≤ t^4 ∧
      optimum t⁻¹ - tailConst*t⁻¹^5 ≤ strictRat (equalRow n) t := by
  obtain ⟨n,x,H⟩ := witness_exists ht
  exact ⟨n,H.pos,H.width,lower_transfer ht H.strict H.close
    (flat_lower (witness_band ht H) rfl H.grid H.tuned)⟩

end SmallCaps.GV


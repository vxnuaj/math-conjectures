import SmallCaps.TailWitness

noncomputable section
namespace SmallCaps.GV
open Real Finset MeasureTheory Filter Topology
variable {x y t v u α b : ℝ} {n : ℕ}
open SmallCaps.Tilt
open Complex (I)
variable {h : ℝ} {a : Vec n}

def strictTail (a : Vec n) (t : ℝ) := E (fun x => if t < lin a x then (1:ℝ) else 0)
def strictRat (a : Vec n) (t : ℝ) := strictTail a t / gaussTail t

theorem strict_upper (a : Vec n) (t : ℝ) : strictTail a t ≤ upperTail a t := by
  apply E_le
  intro x
  split_ifs <;> linarith

theorem strict_shift (a : Vec n) (h : t < x) : upperTail a x ≤ strictTail a t := by
  apply E_le
  intro y
  split_ifs <;> linarith

theorem normal_charge (ht : 0 < t) (hx : t ≤ x) :
    0 ≤ gaussTail t - gaussTail x ∧ gaussTail t - gaussTail x ≤ (x-t)*φ t := by
  have hi (u v : ℝ) : IntervalIntegrable φ volume u v := φ_integrable.intervalIntegrable
  have he : gaussTail t - gaussTail x = ∫ z in t..x, φ z := by
    unfold gaussTail response
    linarith only [intervalIntegral.integral_add_adjacent_intervals (hi 0 t) (hi t x)]
  rw [he]
  constructor
  · exact intervalIntegral.integral_nonneg hx (fun z _ => (φ_pos z).le)
  have hm := intervalIntegral.integral_mono_on hx (hi t x)
    (intervalIntegrable_const (c := φ t)) (by
      intro z hz
      unfold φ
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply exp_le_exp.mpr
      linarith only [pow_le_pow_left₀ ht.le hz.1 2])
  rwa [intervalIntegral.integral_const,smul_eq_mul] at hm

theorem normal_compare (ht : 1000 ≤ t) (hx : t ≤ x) (hd : x-t ≤ 1000*t⁻¹^6) :
    gaussTail x ≤ gaussTail t ∧
    gaussTail t-gaussTail x ≤ 2000*t⁻¹^5*gaussTail t := by
  have ht' : 0 < t := by linarith only [ht]
  have hm := mills_low ht
  rw [mills_eq ht',le_div_iff₀ (φ_pos t)] at hm
  have hp : φ t ≤ 2*t*gaussTail t := by linarith only [hm,φ_pos t]
  obtain ⟨hl,hu⟩ := normal_charge ht' hx
  refine ⟨sub_nonneg.mp hl,hu.trans ?_⟩
  apply (mul_le_mul hd hp (φ_pos _).le (by positivity)).trans_eq
  field_simp
  ring

theorem optimum_small (ht : 1000 ≤ t) : 0 ≤ optimum t⁻¹ ∧ optimum t⁻¹ ≤ 2 := by
  have ht' : 0 < t := by linarith only [ht]
  have hp : t⁻¹ ≤ 1/1000 := by rw [inv_le_iff_one_le_mul₀ ht']; linarith only [ht]
  unfold optimum
  exact ⟨by positivity,by linarith only [pow_le_pow_left₀ (inv_pos.mpr ht').le hp 2, pow_le_pow_left₀ (inv_pos.mpr ht').le hp 4]⟩

theorem optimum_move (ht : 1000 ≤ t) (hx : t ≤ x) (hd : x-t ≤ 1000*t⁻¹^6) :
    optimum t⁻¹-optimum x⁻¹ ≤ 48000*t⁻¹^5 := by
  have ht' : 0 < t := by linarith only [ht]
  have hx' := ht'.trans_le hx
  have hp : t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith only [ht])
  have hq : x⁻¹ ≤ t⁻¹ := by simpa only [one_div] using one_div_le_one_div_of_le ht' hx
  have he : t⁻¹-x⁻¹ ≤ 1000*t⁻¹^6 := by
    apply le_trans _ hd
    rw [show t⁻¹-x⁻¹ = (x-t)/(t*x) by field_simp]
    apply div_le_self (sub_nonneg.mpr hx)
    nlinarith only [ht,hx]
  have hj : (t⁻¹+x⁻¹)*(3+21/2*(t⁻¹^2+x⁻¹^2)) ≤ 48 := by
    have hu : t⁻¹+x⁻¹ ≤ 2 := by linarith only [hp,hq]
    have hv : 3+21/2*(t⁻¹^2+x⁻¹^2) ≤ 24 := by
      linarith only [pow_le_pow_left₀ (inv_pos.mpr ht').le hp 2,
        pow_le_pow_left₀ (inv_pos.mpr hx').le (hq.trans hp) 2]
    linarith only [mul_le_mul hu hv (by positivity) (by norm_num)]
  unfold optimum
  linarith only [mul_le_mul he hj (by positivity) (by positivity),
    pow_le_pow_of_le_one (inv_pos.mpr ht').le hp (by decide : 5 ≤ 6)]

end SmallCaps.GV


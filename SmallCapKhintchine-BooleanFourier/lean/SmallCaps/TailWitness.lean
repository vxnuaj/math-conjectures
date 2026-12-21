import SmallCaps.TailRound

noncomputable section
namespace SmallCaps.GV
open Real Finset MeasureTheory Filter Topology
variable {x y t v u α b : ℝ} {n : ℕ}
open SmallCaps.Tilt
open Complex (I)
variable {h : ℝ} {a : Vec n}

/-! Geometric estimates for a strict witness near the optimal spacing. -/

structure Witness (t x : ℝ) (n : ℕ) : Prop where
  pos : 0 < n
  strict : t < x
  close : x-t ≤ 1000*t⁻¹^6
  width : |(n:ℝ)-t^6/36| ≤ t^4
  tuned : |spacing x (1/√n)-6| ≤ 300*x⁻¹^2
  grid : aligned (equalRow n) x (1/√n)

theorem witness_width (ht : 1000 ≤ t) {j : ℕ} (hj : t^4/12 ≤ j) (hj' : (j:ℝ) ≤ t^4/12+t^2)
    (h₁ : 0 < 4*(j:ℝ)^2-t^2*n) (h₂ : 4*(j:ℝ)^2-t^2*n ≤ 16*t) :
    t^6/40 ≤ n ∧ |(n:ℝ)-t^6/36| ≤ t^4 := by
  have ht' : 0 < t := by linarith only [ht]
  have ht2 : 1000000 ≤ t^2 := by nlinarith only [ht]
  have hp : 1000000*t ≤ t^6 := by
    have hb := pow_le_pow_right₀ (show 1 ≤ t by linarith only [ht]) (by decide : 2 ≤ 5)
    linarith only [mul_le_mul_of_nonneg_right (ht2.trans hb) ht'.le]
  have hm := pow_le_pow_left₀ (by positivity) hj 2
  have hu := pow_le_pow_left₀ (Nat.cast_nonneg _) hj' 2
  rw [abs_le]
  refine ⟨?_,?_,?_⟩ <;> apply le_of_mul_le_mul_left _ (pow_pos ht' 2)
  · linarith only [hm,h₂,hp,ht',mul_le_mul_of_nonneg_right ht2 (show 0 ≤ t^6 by positivity)]
  · linarith only [hm,h₂,hp,ht']
  linarith only [hu,h₁,mul_le_mul_of_nonneg_right ht2 (show 0 ≤ t^4 by positivity),
    show 0 ≤ t^4 by positivity]

theorem witness_location (ht : 1000 ≤ t) {j : ℕ} (hn : t^6/40 ≤ n)
    (h₁ : 0 < 4*(j:ℝ)^2-t^2*n) (h₂ : 4*(j:ℝ)^2-t^2*n ≤ 16*t)
    (hx : x = 2*j/√(n:ℝ)) :
    t < x ∧ x-t ≤ 1000*t⁻¹^6 ∧ x^2 ≤ t^2+1 := by
  have ht' : 0 < t := by linarith only [ht]
  have hn' : 0 < (n:ℝ) := (show 0 < t^6/40 by positivity).trans_le hn
  have hx' : 0 ≤ x := by rw [hx]; positivity
  have he : x^2*n = 4*(j:ℝ)^2 := by
    rw [hx,div_pow,sq_sqrt hn'.le]
    field_simp
    ring
  have hs : t < x := by
    apply (sq_lt_sq₀ ht'.le hx').mp
    apply lt_of_mul_lt_mul_right _ hn'.le
    linarith only [he,h₁]
  have hm : (x^2-t^2)*t^6 ≤ 640*t := by
    linarith only [he,h₂,mul_le_mul_of_nonneg_left hn (sub_nonneg.mpr (pow_le_pow_left₀ ht'.le hs.le 2))]
  refine ⟨hs,?_,?_⟩
  · rw [inv_pow,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
    apply le_of_mul_le_mul_left _ ht'
    linarith only [hm,ht',mul_nonneg (mul_pos (sub_pos.mpr hs) (ht'.trans hs)).le
      (show 0 ≤ t^6 by positivity)]
  apply le_of_mul_le_mul_right _ (pow_pos ht' 6)
  have hp := pow_le_pow_right₀ (show 1 ≤ t by linarith only [ht]) (by decide : 2 ≤ 6)
  linarith only [hp,hm,mul_le_mul_of_nonneg_left ht ht'.le,ht']

theorem witness_spacing (ht : 1000 ≤ t) {j : ℕ} (hj : t^4/12 ≤ j) (hj' : (j:ℝ) ≤ t^4/12+t^2)
    (hn : 0 < n) (hx : x = 2*j/√(n:ℝ)) (hs : t < x) (hu : x^2 ≤ t^2+1) :
    |spacing x (1/√n)-6| ≤ 300*x⁻¹^2 := by
  have ht' : 0 < t := by linarith only [ht]
  have hx' := ht'.trans hs
  have hjp : 0 < (j:ℝ) := (show 0 < t^4/12 by positivity).trans_le hj
  have hw : spacing x (1/√n)* (2*j) = x^4 := by
    rw [spacing,hx]
    field_simp
  have hl : t^4 ≤ x^4 := pow_le_pow_left₀ ht'.le hs.le 4
  have hq : x^4 ≤ t^4+3*t^2 := by
    linarith only [pow_le_pow_left₀ (sq_nonneg _) hu 2,show 1 ≤ t^2 by nlinarith only [ht]]
  have hh : |x^4-6*(2*j)| ≤ 12*t^2 :=
    abs_le.mpr ⟨by linarith only [hl,hj'],by linarith only [hq,hj,sq_nonneg t]⟩
  have hm : x^2 ≤ 2*t^2 := by nlinarith only [hu,ht]
  rw [inv_pow,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*(j:ℝ))
  rw [← mul_assoc,← abs_of_pos (by positivity : 0 < (2:ℝ)*j),← abs_mul,
    mul_sub,mul_comm (2*(j:ℝ)),hw,abs_of_pos (by positivity : 0 < (2:ℝ)*j)]
  rw [mul_comm (2*(j:ℝ)) 6]
  linarith only [mul_le_mul hh hm (sq_nonneg _) (by positivity),hj,show 0 ≤ t^4 by positivity]

theorem witness_exists (ht : 1000 ≤ t) : ∃ n x, Witness t x n := by
  obtain ⟨j,N,hj,hj',h₁,h₂⟩ := rounding ht (c := 1/12) (by norm_num)
  rw [← div_eq_mul_one_div] at hj hj'
  let n := 2*N
  have he : (n:ℝ) = 2*N := by unfold n; push_cast; rfl
  have hl : 0 < 4*(j:ℝ)^2-t^2*n := by rw [he]; linarith only [h₁]
  have hu : 4*(j:ℝ)^2-t^2*n ≤ 16*t := by rw [he]; linarith only [h₂]
  obtain ⟨hn,hw⟩ := witness_width ht hj hj' hl hu
  have ht' : 0 < t := by linarith only [ht]
  have hn' : 0 < n := Nat.cast_pos.mp ((show 0 < t^6/40 by positivity).trans_le hn)
  obtain ⟨hs,hb,hc⟩ := witness_location ht hn hl hu rfl
  exact ⟨n,2*j/√(n:ℝ),hn',hs,hb,hw,witness_spacing ht hj hj' hn' rfl hs hc,flat_align hn' rfl⟩

end SmallCaps.GV


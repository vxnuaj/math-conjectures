import EvenKhintchine.Ratio

/-! A Wallis squeeze with an explicit remainder. -/
noncomputable section
namespace EK.Transition
open Real MeasureTheory Filter Topology Set
variable {m : ℕ}

def centralArea (m : ℕ) := ∫ x in -(π/2)..π/2, cos x ^ m

theorem J_scaled (hm : 0 < m) : J m = √m * centralArea m := by
  have hs : 0 < √m := by positivity
  have hr : √m*π/2/√m = π/2 := by field_simp
  rw [J,window,← intervalIntegral.integral_of_le (by linarith [show 0 < √m*π by positivity]),
    intervalIntegral.integral_comp_div (fun x => cos x ^ m) hs.ne',
    neg_div,hr,smul_eq_mul]
  rfl

theorem central_step (m : ℕ) :
    centralArea (m+2) = ((m:ℝ)+1)/(m+2) * centralArea m := by
  unfold centralArea
  rw [integral_cos_pow]
  simp

theorem J_square (hm : 0 < m) : J m ^ 2 = (m:ℝ)*centralArea m ^ 2 := by
  rw [J_scaled hm,mul_pow,sq_sqrt (by positivity)]

theorem J_step (hm : 0 < m) :
    J m ^ 2 ≤ J (m+2) ^ 2 ∧
    J (m+2)^2 + J (m+2)^2/(↑(m+2:ℕ):ℝ) ≤ J m^2 + J m^2/(m:ℝ) := by
  rw [J_square hm,J_square (by omega : 0 < m+2),central_step]
  push_cast
  constructor
  · field_simp
    linarith only [sq_nonneg (centralArea m)]
  · field_simp
    linarith only [sq_nonneg (centralArea m), mul_nonneg (Nat.cast_nonneg (α:=ℝ) m)
      (sq_nonneg (centralArea m))]

theorem J_enclosure (hm : 0 < m) :
    J m ^ 2 ≤ area ^ 2 ∧ area ^ 2 ≤ J m^2 + J m^2/(m:ℝ) := by
  let n (j : ℕ) := m+2*j
  have ht : Tendsto n atTop atTop := tendsto_atTop_mono (f:=fun j => j)
    (fun j => by unfold n;omega) tendsto_id
  have hs := (J_limit.comp ht).pow 2
  have h (j : ℕ) : J m ^ 2 ≤ J (n j) ^ 2 ∧
      J (n j)^2 + J (n j)^2/(n j:ℝ) ≤ J m^2 + J m^2/(m:ℝ) := by
    induction j with
    | zero => simp [n]
    | succ j ih =>
      rw [show n (j+1)=n j+2 by unfold n;omega]
      have h1 := J_step (show 0 < n j by unfold n;omega)
      exact ⟨ih.1.trans h1.1,h1.2.trans ih.2⟩
  have hd := hs.add (hs.div_atTop (tendsto_natCast_atTop_atTop.comp ht))
  rw [add_zero] at hd
  exact ⟨ge_of_tendsto' hs (fun j => (h j).1),le_of_tendsto' hd (fun j => (h j).2)⟩

theorem J_nn (hm : 0 < m) : 0 ≤ J m := by
  apply setIntegral_nonneg (show MeasurableSet (window m) from measurableSet_Ioc)
  intro x hx
  exact pow_nonneg (cos_nonneg_of_mem_Icc (abs_le.mp (in_window hm hx))) _

theorem J_error (hm : 0 < m) : |J m-area| ≤ area/m := by
  obtain ⟨h1,h2⟩ := J_enclosure hm
  have ha := area_pos
  have hj := J_nn hm
  have hh : J m ≤ area := by nlinarith
  rw [abs_of_nonpos (sub_nonpos.mpr hh),neg_sub]
  apply le_of_mul_le_mul_left _ ha
  rw [← mul_div_assoc,← sq]
  linarith only [h2,div_le_div_of_nonneg_right h1 (Nat.cast_nonneg m),
    mul_le_mul_of_nonneg_left hh hj]
end EK.Transition

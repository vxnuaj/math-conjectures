import SmallCaps.InverseTheorem

noncomputable section
namespace SmallCaps.QI
open Real Finset Filter Topology MeasureTheory
variable {n k j m : ℕ} {x y z t a b r h s u v B c : ℝ} {o : Bool} {A d e w : Vec n} {p : Fin n → ℤ}

def turn (A : Vec n) (p : Fin n → ℤ) : Fin n → ℤ :=
  fun i => if 0 ≤ A i then p i else -p i

theorem turn_twice (A : Vec n) (p : Fin n → ℤ) : turn A (turn A p) = p := by
  ext i
  unfold turn
  split <;> simp

theorem turn_parity (A : Vec n) (hp : phaseParity o p) : phaseParity o (turn A p) := by
  let l := ∑ i, if 0 ≤ A i then (0:ℤ) else p i
  have hh : (∑ i, turn A p i) = (∑ i,p i)-2*l := by
    unfold l
    rw [mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    unfold turn
    split <;> ring
  have h : Even (2*l) := ⟨l,two_mul l⟩
  simpa only [phaseParity,hh,Int.even_sub,Int.odd_sub,h,iff_true] using hp

def phaseNorm (A : Vec n) (v : ℝ) (p : Fin n → ℤ) :=
  √(∑ i, (v*A i-π*(p i:ℝ))^2)

theorem turn_sq (A : Vec n) (v : ℝ) (p : Fin n → ℤ) :
    (phaseNorm A v p)^2 = ∑ i, (v*|A i|-π*(turn A p i:ℝ))^2 := by
  rw [phaseNorm,sq_sqrt (by positivity)]
  apply sum_congr rfl
  intro i _
  rw [turn]
  split
  · rename_i h
    rw [abs_of_nonneg h]
  rename_i h
  rw [abs_of_neg (lt_of_not_ge h),Int.cast_neg]
  ring

theorem turn_residual (hv : 0 < v) (A : Vec n) (p : Fin n → ℤ) :
    phaseErrorSq A (π/v) (turn A p) = (phaseNorm A v p / π)^2 := by
  rw [phaseErrorSq,div_pow (phaseNorm _ _ _),turn_sq,sum_div,sum_div]
  apply sum_congr rfl
  intro i _
  field_simp

theorem turn_cost (hv : 0 < v) (A : Vec n) (p : Fin n → ℤ) (o : Bool) :
    phaseCost o A (π/v) (turn A p) =
      |(√(fourth A)*v/π)^2-1|+power o (phaseNorm A v p/π) := by
  have he : fourth A/(π/v)^2=(√(fourth A)*v/π)^2 := by
    rw [div_pow (√(fourth A)*v),mul_pow,sq_sqrt (show 0 ≤ fourth A by unfold fourth; positivity)]
    field_simp
  rw [phaseCost,turn_residual hv,he,sqrt_sq (by unfold phaseNorm; positivity),power]

def deviation (A : Vec n) := (moment A/c₀-1)/fourth A

theorem deviation_eq (o : Bool) (A : Vec n) :
    endpointGap o A = 1+4*sign o*deviation A := by
  unfold endpointGap normalizedError sign deviation c₀
  ring

theorem paid_gap (o : Bool) (hn : normSq A = 1) (hu : fourth A ≤ 1/10000) :
    -(500000000000000*√(fourth A)) ≤ endpointGap o A := by
  obtain ⟨r,_,p,_,h⟩ := (quantitative_inverse_explicit A hn hu o).1
  linarith only [h,phase_nonneg A r p o,abs_nonneg (fourth A/r^2-1)]

end SmallCaps.QI


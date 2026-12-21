import SmallCaps.MassLinear

noncomputable section
namespace SmallCaps.Grid
open Real Finset Filter Topology MeasureTheory
variable {n k j m l : ℕ} {x y z t a b r h s u v B c : ℝ} {o : Bool} {f g : ℝ → ℝ} {A d e w : Vec n} {i : Fin n} {p : Fin n → ℤ}
variable {β : Fin n → ℕ} {S T : Finset (Fin n)}

/-! The shift in reciprocal fourth mass relative to the integer N-H. -/
def nonlinear (β : Fin n → ℕ) (a : ℝ) (w : Vec n) :=
  fourth (addRow β a w) - fourth (coeffs β) - 4*a*linearTerm β w

theorem coord_cost (β : Fin n → ℕ) (i : Fin n) :
    (β i:ℝ)^2 ≤ 1+√(H β) := by
  have hl : charge (β i) ≤ H β :=
    single_le_sum (f := fun j => charge (β j)) (fun _ _ => charge_nn _) (mem_univ i)
  have he : remainderWeight (β i) ≤ √(H β) :=
    le_sqrt_of_sq_le ((remainder_calc _).2.2.trans hl)
  linarith only [he,show (β i:ℝ)^2-1 ≤ remainderWeight (β i) from le_max_left _ _]

theorem nonlinear_bounds (h : Form A β a w) (hu : a ≤ 1) :
    0 ≤ nonlinear β a w ∧ nonlinear β a w ≤ (11+8*√(H β))*a^2 := by
  have he : nonlinear β a w =
      ∑ i, (((2*(β i:ℝ)+a*w i)^2+2*(β i:ℝ)^2)*(a*w i)^2) := by
    have ho : ∑ i, 4*a*((β i:ℝ)*w i) = 0 := by
      rw [← mul_sum,show ∑ i, (β i:ℝ)*w i=0 from h.perp,mul_zero]
    rw [nonlinear,← sub_zero (fourth _-fourth _-_),← ho,fourth,fourth,linearTerm,
      mul_sum,← sum_sub_distrib,← sum_sub_distrib,← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    simp only [addRow,coeffs]
    ring
  rw [he]
  refine ⟨sum_nonneg (fun _ _ => by positivity),?_⟩
  have h1 : normSq (fun i => a*w i) ≤ a^2 := by
    rw [QI.scaled_norm]; exact mul_le_of_le_one_right (sq_nonneg _) h.unit
  apply le_trans _ (mul_le_mul_of_nonneg_left h1 (show 0 ≤ 11+8*√(H β) by positivity))
  rw [normSq,mul_sum]
  apply sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have hm : |a*w i| ≤ 1 := by
    rw [abs_mul,abs_of_nonneg h.nn]
    exact (mul_le_of_le_one_right h.nn (unit_coord h.unit _)).trans hu
  have ht := pow_le_pow_left₀ (abs_nonneg _) hm 2
  rw [sq_abs,one_pow] at ht
  linarith only [ht,sq_nonneg ((β i:ℝ)-a*w i),coord_cost β i]

/-- A convenient form keeping the excess square and the linear perturbation
on the same side, without a fourth moment in a denominator. -/
theorem Form.shift (h : Form A β a w) (hx : 0 < x) (hq : x*fourth A=1) :
    (((size β:ℝ)+H β)/x)*(x-((size β:ℝ)-H β)) =
      H β^2/x + 2*((size β:ℝ)/x)*a^2 + a^4/x - 4*a*linearTerm β w - nonlinear β a w := by
  have hu : (((size β:ℝ)+a^2)^2)*fourth A=fourth (addRow β a w) := by
    have he : fourth (unitRow β a w)=radius β a^4*fourth (addRow β a w) := by
      simp only [unitRow,fourth,mul_pow,← mul_sum]
    rw [h.eq,reflect_four,show 4=2*2 by rfl,pow_mul,radius_sq] at he
    rw [he]
    have hi := h.pos
    field_simp
  have h1 : x*fourth (addRow β a w)=((size β:ℝ)+a^2)^2 := by
    rw [← hu,mul_left_comm,hq,mul_one]
  rw [nonlinear,H_eq]
  field_simp
  linarith only [h1]

theorem charge_even (β : Fin n → ℕ) : ∃ j : ℤ, H β=2*j := by
  have hh (S : Finset (Fin n)) : Even (∑ i ∈ S, ((β i:ℤ)^4-(β i:ℤ)^2)) := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert i S hi ih =>
      rw [sum_insert hi]
      apply Even.add _ ih
      rw [show (β i:ℤ)^4-(β i:ℤ)^2 = (β i:ℤ)^2*((β i:ℤ)^2-1) by ring,
        Int.even_mul,Int.even_sub]
      simp [or_iff_not_imp_left]
  obtain ⟨j,hj⟩ := hh univ
  refine ⟨j,?_⟩
  unfold H excess charge
  rw [two_mul]
  exact_mod_cast hj

theorem shift_grid (hp : QI.parity o (size β)) (hk : QI.parity o k) :
    ∃ j : ℤ, (size β:ℝ)-H β-k=2*j := by
  have he : Even ((size β:ℤ)-(k:ℤ)) := by
    rw [Int.even_sub,Int.even_coe_nat,Int.even_coe_nat]
    cases o
    · exact iff_of_true hp hk
    exact iff_of_false (Nat.not_even_iff_odd.mpr hp) (Nat.not_even_iff_odd.mpr hk)
  obtain ⟨j,hj⟩ := he
  obtain ⟨l,hl⟩ := charge_even β
  have hm : (size β:ℝ)-k=(j:ℝ)+j := by exact_mod_cast hj
  refine ⟨j-l,?_⟩
  push_cast
  linarith only [hm,hl]

end SmallCaps.Grid


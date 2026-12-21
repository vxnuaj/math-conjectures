import SmallCaps.BoundaryExtend

noncomputable section
namespace SmallCaps.Grid
open Real Finset Filter Topology MeasureTheory
variable {n k j m l : ℕ} {x y z t a b r h s u v B c : ℝ} {o : Bool} {f g : ℝ → ℝ} {A d e w : Vec n} {i : Fin n} {p : Fin n → ℤ}
variable {β : Fin n → ℕ} {S T : Finset (Fin n)}

def turned (β : Fin n → ℕ) (w : Vec n) (a : ℝ) : Vec n :=
  fun i => if β i=0 then |w i| else sg a*w i

theorem turned_abs (β : Fin n → ℕ) (w : Vec n) (a : ℝ) (i : Fin n) :
    |turned β w a i|=|w i| := by
  rw [turned]
  split
  · exact abs_abs _
  unfold sg
  split <;> simp

theorem turned_unit (β : Fin n → ℕ) (hw : normSq w=1) (a : ℝ) :
    normSq (turned β w a)=1 := by
  have he (i : Fin n) : (turned β w a i)^2=w i^2 := by
    rw [← sq_abs,turned_abs,sq_abs]
  simpa only [normSq,he] using hw

theorem turned_moment (β : Fin n → ℕ) (w : Vec n) (a : ℝ) :
    moment (turned β w a)=moment w := by
  rw [← reflect_moment (turned β w a),← reflect_moment w]
  simp_rw [turned_abs]

theorem turned_orth (he : QI.orth (coeffs β) w) (a : ℝ) :
    QI.orth (coeffs β) (turned β w a) := by
  apply Eq.trans _ (QI.scaled_orth he (sg a))
  apply sum_congr rfl
  intro i _
  by_cases h : β i=0 <;> simp [turned,h,coeffs]

theorem turned_linear (β : Fin n → ℕ) (w : Vec n) (a : ℝ) :
    |a| *linearTerm β (turned β w a)=a*linearTerm β w := by
  rw [linearTerm,linearTerm,mul_sum,mul_sum]
  apply sum_congr rfl
  intro i _
  by_cases h : β i=0
  · simp [turned,h]
  rw [turned,if_neg h,sg]
  split
  · rw [abs_of_nonneg (by assumption),one_mul]
  rw [abs_of_neg (by linarith)]
  ring

theorem abs_add_row (β : Fin n → ℕ) (hw : normSq w=1) (ha : |a| ≤ 1) :
    addRow β |a| (turned β w a)=(fun i => |addRow β a w i|) := by
  ext i
  by_cases h : β i=0
  · simp [addRow,coeffs,turned,h,abs_mul]
  have ht : 1 ≤ (β i:ℝ) := by exact_mod_cast (show 1 ≤ β i by omega)
  have hi : |a*w i| ≤ 1 := by rw [abs_mul]; exact mul_le_one₀ ha (abs_nonneg _) (unit_coord hw.le i)
  have he : 0 ≤ coeffs β i+a*w i := by
    unfold coeffs; linarith only [ht,(abs_le.mp hi).1]
  dsimp only [addRow]
  rw [abs_of_nonneg he,turned,if_neg h,sg]
  split
  · rw [abs_of_nonneg (by assumption),one_mul]
  rw [abs_of_neg (by linarith)]
  ring

theorem turned_form (hk : 0 < size β) (hw : normSq w=1)
    (he : QI.orth (coeffs β) w) (ha : |a| ≤ 1) :
    Form (unitRow β a w) β |a| (turned β w a) := by
  have ht := turned_unit β hw a
  refine ⟨hk,abs_nonneg _,ht.le,Or.inr ht,turned_orth he _,?_⟩
  have hh : radius β |a|=radius β a := by rw [radius,radius,sq_abs]
  have hp : 0 ≤ radius β a := by unfold radius; positivity
  ext i
  rw [unitRow,unitRow,hh,abs_add_row β hw ha,abs_mul,abs_of_nonneg hp]

theorem drift_real (hk : 0 < size β) (hw : normSq w=1)
    (he : QI.orth (coeffs β) w) (ha : |a| ≤ 1)
    (hx : 1 ≤ x) (hr : (size β:ℝ)/x ≤ 2) (hb : H β ≤ B) :
    |drift β a w x| ≤ (16+8*√B)*a^2 := by
  have hh := drift_abs (turned_form hk hw he ha) hx hr ha hb
  rw [drift,nonlinear,abs_add_row β hw ha,reflect_four,sq_abs,
    Even.pow_abs (by decide : Even (4:ℕ)),mul_assoc 4,turned_linear] at hh
  rwa [drift,nonlinear,mul_assoc 4]

end SmallCaps.Grid


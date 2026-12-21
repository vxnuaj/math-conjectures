import SmallCaps.InverseProfile

noncomputable section
namespace SmallCaps.QI
open Real Finset Filter Topology MeasureTheory
variable {n k j m : ℕ} {x y z t a b r h s u v B c : ℝ} {o : Bool} {A d e w : Vec n} {p : Fin n → ℤ}

def index (o : Bool) : ℝ := if o then 2 else 1
def expense (b : ℝ) (A : Vec n) (r : ℝ) (p : Fin n → ℤ) :=
  |fourth A/r^2-1|+(√(phaseErrorSq A r p))^b

def Necessary (o : Bool) (b : ℝ) :=
  ∃ C τ : ℝ, 1 ≤ C ∧ 0 < τ ∧ ∀ {n : ℕ} (A : Vec n), normSq A = 1 → fourth A ≤ τ →
    ∃ r : ℝ, 0 < r ∧ ∃ p : Fin n → ℤ, phaseParity o p ∧
      expense b A r p ≤ C*(endpointGap o A+C*√(fourth A))

def Sufficient (o : Bool) (b : ℝ) :=
  ∃ C τ : ℝ, 1 ≤ C ∧ 0 < τ ∧ ∀ {n : ℕ} (A : Vec n), normSq A = 1 → fourth A ≤ τ →
    ∀ r : ℝ, 0 < r → ∀ p : Fin n → ℤ, phaseParity o p →
      endpointGap o A ≤ C*(expense b A r p+√(fourth A))

theorem index_pos (o : Bool) : 0 < index o := by cases o <;> norm_num [index]

theorem expense_eq (o : Bool) (A : Vec n) (r : ℝ) (p : Fin n → ℤ) :
    expense (index o) A r p = phaseCost o A r p := by
  cases o
  · simp [expense,index,phaseCost]
  simp only [expense,index,phaseCost,if_true,rpow_two,sq_sqrt
    (show 0 ≤ phaseErrorSq A r p by unfold phaseErrorSq; positivity)]

theorem profileLoss_est (o : Bool) (ht : 0 < t) (hu : t ≤ 1) :
    2*t^index o ≤ profileLoss o t ∧ profileLoss o t ≤ 4*t^index o := by
  cases o <;> simp only [index,profileLoss,rate,sign,if_true,Bool.false_eq_true,if_false,
    rpow_one,rpow_two] <;> constructor <;> nlinarith

theorem grid_dist (h1 : t/2 ≤ x) (h2 : x ≤ 1/2) (l : ℤ) :
    t/2 ≤ |x-l| := by
  rcases le_or_gt l 0 with hl|hl
  · have hh : (l:ℝ) ≤ 0 := by exact_mod_cast hl
    linarith only [h1,hh,le_abs_self (x-l)]
  have hh : 1 ≤ (l:ℝ) := by exact_mod_cast (show 1 ≤ l by omega)
  linarith only [h1,h2,hh,neg_le_abs (x-l)]

theorem compare_rad {q b : ℝ} (hb : 0 < b) (hr : 0 < r) (hp : 1/2 ≤ q/b^2)
    (hu : q/b^2 ≤ 2) (h : |q/r^2-1| ≤ 1/2) : 1/2 ≤ b/r ∧ b/r ≤ 2 := by
  have hl := (div_le_iff₀ (by positivity)).mp hu
  have hh := (le_div_iff₀ (by positivity)).mp hp
  have h1 := (div_le_iff₀ (by positivity : 0 < r^2)).mp
    (show q/r^2 ≤ 3/2 by linarith only [(abs_le.mp h).2])
  have h2 := (le_div_iff₀ (by positivity : 0 < r^2)).mp
    (show 1/2 ≤ q/r^2 by linarith only [(abs_le.mp h).1])
  rw [le_div_iff₀ hr,div_le_iff₀ hr]
  constructor <;> apply le_of_sq_le_sq _ (by positivity) <;> linarith only [hl,hh,h1,h2,sq_nonneg r]


theorem coordinate_error (A : Vec n) (hr : 0 < r) (p : Fin n → ℤ) (i : Fin n) :
    |(|A i|/r-p i)| ≤ √(phaseErrorSq A r p) := by
  apply le_sqrt_of_sq_le
  rw [sq_abs,show |A i|/r-p i=(|A i|-r*p i)/r by field_simp,div_pow,phaseErrorSq]
  exact div_le_div_of_nonneg_right
    (single_le_sum (f := fun j => (|A j|-r*p j)^2) (fun _ _ => sq_nonneg _) (mem_univ i))
    (sq_nonneg _)

theorem pert_floor (hk : 0 < k) (ht : 0 < t) (hu : t ≤ 1/4) (hb : 0 < b)
    (h₁ : 1/2 ≤ fourth (pert k t)/(rad k t)^2)
    (h₂ : fourth (pert k t)/(rad k t)^2 ≤ 2) (hr : 0 < r) (p : Fin (k+1) → ℤ) :
    min (1/2) ((t/2)^b) ≤ expense b (pert k t) r p := by
  unfold expense
  rcases le_total (1/2) |fourth (pert k t)/r^2-1| with h|h
  · exact (min_le_left _ _).trans (h.trans (le_add_of_nonneg_right (by positivity)))
  obtain ⟨hl,hh⟩ := compare_rad (rad_pos hk t) hr h₁ h₂ h
  apply le_trans (min_le_right _ _)
  apply le_trans _ (le_add_of_nonneg_left (abs_nonneg _))
  apply rpow_le_rpow (by positivity) _ hb.le
  apply le_trans _ (coordinate_error _ hr p (Fin.natAdd k 0))
  rw [pert,hybrid,Fin.append_right,Nat.cast_one,sqrt_one,div_one,
    abs_of_pos (mul_pos (rad_pos hk t) ht)]
  apply grid_dist
  · rw [mul_div_right_comm]
    linarith only [mul_le_mul_of_nonneg_right hl ht.le]
  rw [mul_div_right_comm]
  linarith only [mul_le_mul hh hu ht.le (by norm_num)]

end SmallCaps.QI


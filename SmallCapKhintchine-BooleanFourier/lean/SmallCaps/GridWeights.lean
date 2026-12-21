import SmallCaps.GridTaylor

noncomputable section
namespace SmallCaps.Grid
open Real Finset Filter Topology MeasureTheory
variable {n k j m l : ℕ} {x y z t a b r h s u v B c : ℝ} {o : Bool} {f g : ℝ → ℝ} {A d e w : Vec n} {i : Fin n} {p : Fin n → ℤ}
variable {β : Fin n → ℕ} {S T : Finset (Fin n)}

def lift (β : Fin n → ℕ) : Fin n → ℤ := fun i => β i
def coeffs (β : Fin n → ℕ) : Vec n := fun i => β i
def size (β : Fin n → ℕ) := ∑ i, β i ^ 2
def load (β : Fin n → ℕ) (S : Finset (Fin n)) := ∑ i ∈ S, (β i:ℝ)^2
def charge (j : ℕ) := (j:ℝ)^4-j^2
def excess (β : Fin n → ℕ) (S : Finset (Fin n)) := ∑ i ∈ S, charge (β i)
def core (β : Fin n → ℕ) := univ.filter (fun i => β i=1)
def rest (β : Fin n → ℕ) := (core β)ᶜ
def H (β : Fin n → ℕ) := excess β univ
def R (β : Fin n → ℕ) := load β (rest β)
def count (β : Fin n → ℕ) := (core β).card

theorem core_mem : i ∈ core β ↔ β i=1 := by simp [core]
theorem rest_mem : i ∈ rest β ↔ β i≠1 := by simp [rest,core_mem]
theorem row_eq (β : Fin n → ℕ) : row (lift β) = coeffs β := by ext; simp [row,lift,coeffs]
theorem size_cast (β : Fin n → ℕ) : (size β:ℝ) = load β univ := by simp [size,load]
theorem size_norm (β : Fin n → ℕ) : normSq (coeffs β) = (size β:ℝ) := (size_cast β).symm
theorem H_eq (β : Fin n → ℕ) : H β = fourth (coeffs β)-(size β:ℝ) := by
  simp [H,excess,charge,fourth,coeffs,size_cast,load,sum_sub_distrib]

theorem load_nn (β : Fin n → ℕ) (S : Finset (Fin n)) : 0 ≤ load β S := by
  unfold load; positivity

theorem charge_nn (j : ℕ) : 0 ≤ charge j := by
  rcases j with _|j
  · norm_num [charge]
  exact sub_nonneg.mpr (pow_le_pow_right₀ (by exact_mod_cast (Nat.succ_pos j)) (by decide))

theorem charge_ge (hj : j ≠ 1) : 3*(j:ℝ)^2 ≤ charge j := by
  by_cases h : j=0
  · simp [h,charge]
  have hp : 2 ≤ (j:ℝ) := by exact_mod_cast (show 2 ≤ j by omega)
  unfold charge
  linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hp 2) (sq_nonneg (j:ℝ))]

theorem excess_nn (β : Fin n → ℕ) (S : Finset (Fin n)) : 0 ≤ excess β S :=
  sum_nonneg fun _ _ => charge_nn _

theorem R_nn (β : Fin n → ℕ) : 0 ≤ R β := load_nn _ _
theorem H_nn (β : Fin n → ℕ) : 0 ≤ H β := excess_nn _ _

theorem count_eq (β : Fin n → ℕ) : (count β:ℝ)+R β = size β := by
  have he : load β (core β) = count β := by
    have h : ∑ i ∈ core β, (β i:ℝ)^2 = ∑ _i ∈ core β, (1:ℝ) :=
      sum_congr rfl fun i hi => by simp [core_mem.mp hi]
    simpa [count,load] using h
  rw [← he,size_cast]
  exact sum_add_sum_compl (core β) (fun i => (β i:ℝ)^2)

theorem H_rest (β : Fin n → ℕ) : excess β (rest β) = H β := by
  have h : excess β (core β) = 0 :=
    sum_eq_zero fun i hi => by simp [charge,core_mem.mp hi]
  rw [← zero_add (excess _ _),← h]
  exact sum_add_sum_compl (core β) (fun i => charge (β i))

theorem H_ge (β : Fin n → ℕ) : 3*R β ≤ H β := by
  rw [← H_rest,excess,R,load,mul_sum]
  exact sum_le_sum fun i hi => charge_ge (rest_mem.mp hi)

theorem H_gap (β : Fin n → ℕ) : H β=0 ∨ 12 ≤ H β := by
  by_cases h : ∀ i, β i ≤ 1
  · left
    unfold H excess
    apply sum_eq_zero
    intro i _
    rcases (show β i=0 ∨ β i=1 by have := h i; omega) with he|he <;> simp [charge,he]
  push Not at h
  obtain ⟨i,hi⟩ := h
  have he : (2:ℝ) ≤ β i := by exact_mod_cast hi
  exact Or.inr (le_trans (by linarith only [pow_le_pow_left₀ (by norm_num) he 2,charge_ge hi.ne']
    : 12 ≤ charge (β i)) (single_le_sum (f := fun j => charge (β j))
      (fun _ _ => charge_nn _) (mem_univ i)))

theorem R_member (hi : i ∈ rest β) : (β i:ℝ)^2 ≤ R β :=
  single_le_sum (f := fun j => (β j:ℝ)^2) (fun _ _ => sq_nonneg _) hi

theorem size_parity (hp : phaseParity o (lift β)) : QI.parity o (size β) := by
  have hh (S : Finset (Fin n)) : Even (∑ i ∈ S, ((β i:ℤ)^2 - β i)) := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert i S hi ih =>
      rw [sum_insert hi]
      apply Even.add _ ih
      rw [sq,← mul_sub_one,Int.even_mul,Int.even_sub]
      simp [or_iff_not_imp_left]
  have h1 : Even ((size β:ℤ) - ∑ i, (β i:ℤ)) := by
    simp only [size,Nat.cast_sum,Nat.cast_pow,← sum_sub_distrib]
    exact hh _
  simp only [phaseParity,lift] at hp
  cases o
  · change Even (size β)
    rw [← Int.even_coe_nat]
    exact (Int.even_sub.mp h1).mpr hp
  change Odd (size β)
  rw [← Int.odd_coe_nat,← Int.not_even_iff_odd]
  exact fun h => (Int.not_even_iff_odd.mpr hp) ((Int.even_sub.mp h1).mp h)

end SmallCaps.Grid


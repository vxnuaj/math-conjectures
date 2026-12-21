import SmallCaps.Numerical

/-! Tests against a dictator and a tail supported away from it. -/
noncomputable section
namespace SmallCaps
open Real Finset
variable {n : ℕ} {f : Cube n → ℝ}

theorem dictator_distance (hf : bounded f) (i : Fin n) :
    E (fun x => |f x - sg (block {i} (coeff f) x)|) = 1 - |coeff f i| := by
  have he (x : Cube n) : |f x - sg (block {i} (coeff f) x)| =
      1 + (-sg (coeff f i))*(f x * X x i) := by
    rw [block,sum_singleton]
    have h := abs_le.mp (hf x)
    have ht : sg (coeff f i) = 1 ∨ sg (coeff f i) = -1 := by unfold sg; split <;> simp
    have hx : X x i = 1 ∨ X x i = -1 := by unfold X; split <;> simp
    rcases ht with h₁|h₁ <;> rcases hx with h₂|h₂ <;> rw [h₁,h₂] <;>
      norm_num [sg] <;> first
        | (rw [abs_of_nonpos (by linarith : f x - 1 ≤ 0)]; ring)
        | (rw [abs_of_nonneg (by linarith : 0 ≤ f x + 1)]; ring)
  simp only [he,E_add,E_const,E_mul]
  change 1 + -sg (coeff f i) * coeff f i = _
  rw [neg_mul,sg_mul,sub_eq_add_neg]

theorem other_coeff (hf : bounded f) {i k : Fin n} (hi : k ≠ i) :
    |coeff f k| ≤ 1 - |coeff f i| := by
  have h := coeff_distance f (fun x => sg (block {i} (coeff f) x)) k
  rw [dictator_distance hf,majority_coeff _ (card_singleton i) (by decide),if_neg
    (show k ∉ ({i} : Finset (Fin n)) by simpa),abs_zero,zero_add] at h
  exact h

theorem paired_three (d : Vec n) (i : Fin n) (hi : d i = 0) {σ : ℝ} (hσ : |σ| = 1) :
    E (fun x => |3*σ*X x i + lin d x|) = 3 + E (fun x => max (|lin d x|-3) 0) := by
  have haux (w y : ℝ) (h : |w| = 3) :
      |w+y| + |-w+y| = 2*(3+max (|y|-3) 0) := by
    rw [abs_eq_max_neg] at h
    simp only [abs_eq_max_neg] at *
    rcases le_total w (-w) with hw|hw <;>
      first | rw [max_eq_right hw] at h | rw [max_eq_left hw] at h
    all_goals
      simp only [max_def]
      split_ifs <;> linarith
  have e : ∀ x, |3*σ*X x i + lin d x| + |3*σ*X (flip i x) i + lin d (flip i x)| =
      2*(3+max (|lin d x|-3) 0) := by
    intro x
    have hl := flip_lin d i x
    rw [hi,mul_zero,zero_mul,sub_eq_zero] at hl
    rw [X_flip,mul_neg,← hl]
    apply haux
    have hx : |X x i| = 1 := by unfold X; split <;> norm_num
    rw [abs_mul,abs_mul,hσ,hx]
    norm_num
  apply mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0)
  rw [E_pair i]
  simp only [e,E_mul,E_add,E_const]

end SmallCaps

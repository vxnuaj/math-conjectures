import ForkPolynomial
/-! The ratio of upper to lower partition functions stays in the open
upper half-plane. Series and parallel composition suffice. -/
noncomputable section
open Finset Real
namespace Mass.Hierarchy
variable {I : Type} [DecidableEq I] {U V A X Y : Finset I} {F G : Finset (Fork I)}
  {z : I → ℝ} {b : ℤ}

def good (l : ℤ → ℂ) := 0 < (l 1 / l 0).im

theorem nonvanish {l : ℤ → ℂ} (h : good l) : l 0 ≠ 0 ∧ l 1 ≠ 0 := by
  unfold good at h
  constructor <;> intro e <;> simp [e] at h

theorem flipIm {a b : ℂ} (h : 0 < (a / b).im) : (b / a).im < 0 := by
  have e : a / b ≠ 0 := fun he => by simp [he] at h
  rw [← inv_div,Complex.inv_im]
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr h) (Complex.normSq_pos.mpr e)

theorem goodJoin {l r : ℤ → ℂ} {c : ℤ} (hc : c ∈ two)
    (hl : good l) (hr : good r) : good (merge c l r) := by
  obtain ⟨l₀,l₁⟩ := nonvanish hl
  obtain ⟨r₀,r₁⟩ := nonvanish hr
  unfold good at *
  rcases binary.mp hc with rfl|rfl
  · have e : (l 1 * r 0 + l 0 * r 1) / (l 0 * r 0) = l 1 / l 0 + r 1 / r 0 := by
      field_simp
    rw [(mergeZero _ _).1,(mergeZero _ _).2,e,Complex.add_im]
    exact add_pos hl hr
  have e : (l 1 * r 0 + l 0 * r 1) / (l 1 * r 1) = r 0 / r 1 + l 0 / l 1 := by
    field_simp
  have h : (r 0 / r 1 + l 0 / l 1).im < 0 := by
    rw [Complex.add_im]
    exact add_neg (flipIm hr) (flipIm hl)
  have n : r 0 / r 1 + l 0 / l 1 ≠ 0 := fun he => by simp [he] at h
  rw [(mergeOne _ _).1,(mergeOne _ _).2,← inv_div,e,Complex.inv_im]
  exact div_pos (neg_pos.mpr h) (Complex.normSq_pos.mpr n)

theorem upperRatio (t : Tree U F) (z : I → ℝ) {x : I → ℂ} (h : ∀ i, 0 < (x i).im) :
    good (eval z U F x) := by
  induction t with
  | leaf i =>
    rw [good,(evalLeaf z i x).1,(evalLeaf z i x).2,div_one]
    exact h i
  | branch a b d l r => rw [evalJoin a b d]; exact goodJoin (carryTwo d z) l r
end Mass.Hierarchy

/-
# FiniteSumEquality.lean — Layer 4: equality-from-sum

Manuscript correspondence: the finite-family argument used in Theorem UN(1)
(MANUSCRIPT.md §6): if `n ≥ lo` pointwise on a finite family and the sums
agree, then `n = lo` pointwise. Stated as a reusable lemma over any ordered
cancellative additive commutative monoid, as required by Part XIII Layer 4.

Imported Mathlib results used: `Finset.sum_le_sum`, `Finset.sum_lt_sum`.

Assumptions not encoded by typeclass inference: none.
Exactly equivalent to the manuscript pattern: YES (and slightly more
general: `≤` on the sum side suffices).
-/
import Mathlib

namespace Msverify

variable {α M : Type*} [AddCommMonoid M] [PartialOrder M]
  [IsOrderedCancelAddMonoid M]

/-- **Equality-from-sum.** If `lo ≤ n` pointwise on `s` and
`∑ n ≤ ∑ lo`, then `n = lo` on `s`. -/
theorem eq_of_pointwise_le_of_sum_le {s : Finset α} {lo n : α → M}
    (hle : ∀ a ∈ s, lo a ≤ n a)
    (hsum : ∑ a ∈ s, n a ≤ ∑ a ∈ s, lo a) :
    ∀ a ∈ s, n a = lo a := by
  intro a ha
  by_contra hne
  have hlt : lo a < n a := lt_of_le_of_ne (hle a ha) (Ne.symm hne)
  have : ∑ b ∈ s, lo b < ∑ b ∈ s, n b :=
    Finset.sum_lt_sum hle ⟨a, ha, hlt⟩
  exact absurd (lt_of_lt_of_le this hsum) (lt_irrefl _)

end Msverify

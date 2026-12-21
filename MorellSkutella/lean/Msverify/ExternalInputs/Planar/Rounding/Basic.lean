/-
Real masses for the existence part of Traub, Vargas Koch and Zenklusen,
arXiv:2308.02651v1, Definitions 2.2, 2.6–2.9, 2.12–2.13.
-/
import Msverify.Question

namespace Msverify.Planar

open Finset

variable {J I : Type*}

/-- Two distinct labels cannot alternate on four positions. -/
def NonInterleaving [LinearOrder J] (label : J → I) : Prop :=
  ∀ ⦃a b c d : J⦄, a < b → b < c → c < d →
    label a = label c → label b = label d → label a = label b

/-- An interval or its complement. This includes the empty and full sets. -/
def Circular [LinearOrder J] (S : Finset J) : Prop :=
  Set.OrdConnected (S : Set J) ∨ Set.OrdConnected ((S : Set J)ᶜ)

/-- For each label either membership agrees position by position, or the
entire class occurs on one side and is absent on the other. -/
def UpToBlocks (label : J → I) (S T : Finset J) : Prop :=
  ∀ i, (∀ j, label j = i → (j ∈ S ↔ j ∈ T)) ∨
    (∀ j, label j = i → j ∈ S ∧ j ∉ T) ∨
    (∀ j, label j = i → j ∉ S ∧ j ∈ T)

namespace Rounding

/-- Prefixes include the empty prefix. -/
def Prefix [LinearOrder J] (S : Finset J) : Prop :=
  ∀ ⦃x y : J⦄, y ∈ S → x ≤ y → x ∈ S

variable [LinearOrder J] [Fintype I] [DecidableEq I]
variable (label : J → I) (w : J → ℝ) (d : I → ℝ) (r : I → J)

/-- Signed error at a position, fractional minus integral, when each label
chooses one of its positions by the section `r`. -/
noncomputable def delta (j : J) : ℝ :=
  w j - if r (label j) = j then d (label j) else 0

/-- Sum by labels, in a form which only depends on one representative
per label. -/
theorem sum_delta (hr : ∀ i, label (r i) = i) (S : Finset J) :
    ∑ j ∈ S, delta label w d r j =
      ∑ j ∈ S, w j - ∑ i, (if r i ∈ S then d i else 0) := by
  unfold delta
  rw [sum_sub_distrib, ← sum_fiberwise S label
    (fun j => if r (label j) = j then d (label j) else 0)]
  congr 1
  apply sum_congr rfl
  intro i _
  calc
    _ = ∑ j ∈ S with label j = i, (if r i = j then d i else 0) := by
      apply sum_congr rfl
      intro j hj
      rw [(mem_filter.mp hj).2]
    _ = _ := by rw [sum_ite_eq]; simp [hr]

theorem sum_class (hr : ∀ i, label (r i) = i) (S : Finset J) (i : I) :
    ∑ j ∈ S with label j = i, delta label w d r j =
      ∑ j ∈ S with label j = i, w j - (if r i ∈ S then d i else 0) := by
  rw [sum_delta label w d r hr]
  congr 1
  rw [sum_eq_single i]
  · simp [hr]
  · intro b _ hbi
    simp [hr, hbi]
  · simp

variable [Fintype J]

theorem sum_class_zero (hr : ∀ i, label (r i) = i)
    (hm : ∀ i, ∑ j with label j = i, w j = d i) (i : I) :
    ∑ j with label j = i, delta label w d r j = 0 := by
  rw [sum_class label w d r hr, hm]
  simp

omit [LinearOrder J] in
/-- For any weights summing to zero separately on each class, whole-class
insertions and deletions preserve the signed sum. -/
theorem sum_blocks (f : J → ℝ) (hf : ∀ i, ∑ j with label j = i, f j = 0)
    {S T : Finset J} (hst : UpToBlocks label S T) :
    ∑ j ∈ S, f j = ∑ j ∈ T, f j := by
  rw [← sum_fiberwise S label, ← sum_fiberwise T label]
  apply sum_congr rfl
  intro i _
  have full {U : Finset J} (h : ∀ j, label j = i → j ∈ U) :
      ∑ j ∈ U with label j = i, f j = 0 := by
    rw [← hf i]
    apply sum_congr _ (fun _ _ => rfl)
    ext j
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨And.right, fun hj => ⟨h j hj, hj⟩⟩
  have missing {U : Finset J} (h : ∀ j, label j = i → j ∉ U) :
      ∑ j ∈ U with label j = i, f j = 0 := by
    apply sum_eq_zero
    intro j hj
    exact (h j (mem_filter.mp hj).2 (mem_filter.mp hj).1).elim
  rcases hst i with e | e | e
  · apply sum_congr _ (fun _ _ => rfl)
    ext j
    simp only [mem_filter]
    exact ⟨fun h => ⟨(e j h.2).mp h.1, h.2⟩, fun h => ⟨(e j h.2).mpr h.1, h.2⟩⟩
  · rw [full (U := S) (fun j h => (e j h).1), missing (U := T) (fun j h => (e j h).2)]
  · rw [missing (U := S) (fun j h => (e j h).1), full (U := T) (fun j h => (e j h).2)]

end Rounding
end Msverify.Planar

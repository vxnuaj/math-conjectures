/-
# Corrected projected-cut arithmetic

This file proves the scalar arithmetic behind the reduction of the full
linearized blue-capacity cut family to the special doubled-mid rows.
The retained hypothesis `selected ≤ 2 * count` comes from the total
mid cap two. No graph projection or boxed-integrality theorem is asserted.

The companion exact gate checks all sixteen source/terminal placements,
the minima linearization on exact graph controls, and two false variants
obtained by dropping the mid cap or dropping the special row.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega

namespace Msverify.K3.Q2.ProjectionCuts

open scoped BigOperators

/-- Membership-indicator form of the aggregated blue balance. -/
def blueBalance (s t₁ t₂ : Bool) : ℝ :=
  2 * (if s then 1 else 0) - (if t₁ then 1 else 0) - (if t₂ then 1 else 0)

/-- Membership-indicator form of the total three-terminal balance. -/
def totalBalance (s t₁ t₂ t₃ : Bool) : ℝ :=
  3 * (if s then 1 else 0) - (if t₁ then 1 else 0) -
    (if t₂ then 1 else 0) - (if t₃ then 1 else 0)

/-- For a cut and a subset `D` of its mid exits, `count = |D|`,
`selected = h(D)`, `other = h(δ⁺S \ D)`, and `entering = h(δ⁻S)`.
Total balance, nonnegativity, the retained mid cap, and the single
exceptional terminal placement imply the linearized cut row for `D`.

Every branch below explicitly splits all sixteen source/terminal
placements. This theorem is scalar: graph-to-cut sum identities and
the capacitated-flow equivalence are outside its formal scope. -/
theorem linearized_cut_of_special
    (s t₁ t₂ t₃ : Bool) (count : ℕ)
    (selected other entering : ℝ)
    (hother : 0 ≤ other) (hentering : 0 ≤ entering)
    (hcap : selected ≤ 2 * (count : ℝ))
    (hbalance : selected + other - entering = totalBalance s t₁ t₂ t₃)
    (hspecial : s = true → t₁ = false → t₂ = false → t₃ = true →
      count = 1 → 1 ≤ other) :
    blueBalance s t₁ t₂ ≤ other + (count : ℝ) := by
  by_cases hzero : count = 0
  · subst count
    cases s <;> cases t₁ <;> cases t₂ <;> cases t₃ <;>
      norm_num [blueBalance, totalBalance] at * <;> linarith
  · by_cases hone : count = 1
    · subst count
      cases s <;> cases t₁ <;> cases t₂ <;> cases t₃ <;>
        norm_num [blueBalance, totalBalance] at * <;> linarith
    · have htwo_nat : 2 ≤ count := by omega
      have htwo : (2 : ℝ) ≤ (count : ℝ) := by exact_mod_cast htwo_nat
      cases s <;> cases t₁ <;> cases t₂ <;> cases t₃ <;>
        norm_num [blueBalance, totalBalance] at hbalance ⊢ <;> linarith

/-- In the exceptional placement, the singleton linearized cut is
exactly the retained special row. -/
theorem special_iff_singleton_linearized (other : ℝ) :
    blueBalance true false false ≤ other + (1 : ℝ) ↔ 1 ≤ other := by
  norm_num [blueBalance]
  constructor <;> intro h <;> linarith

/-- Exact finite-set wrapper: assuming total cut balance, nonnegative
exit and entry loads, and total mid cap two, the complete linearized
cut family is equivalent to the special singleton rows. This packages
the scalar lemma without asserting any graph-flow existence theorem. -/
theorem linearized_family_iff_special
    {A : Type*} [DecidableEq A]
    (s t₁ t₂ t₃ : Bool) (exits mids : Finset A) (h : A → ℝ)
    (entering : ℝ) (hmids : mids ⊆ exits)
    (hnonneg : ∀ a ∈ exits, 0 ≤ h a) (hentering : 0 ≤ entering)
    (hcap : ∀ a ∈ mids, h a ≤ 2)
    (hbalance : (∑ a ∈ exits, h a) - entering = totalBalance s t₁ t₂ t₃) :
    (∀ D ⊆ mids,
      blueBalance s t₁ t₂ ≤ (∑ a ∈ exits \ D, h a) + (D.card : ℝ)) ↔
    (s = true → t₁ = false → t₂ = false → t₃ = true →
      ∀ a ∈ mids, 1 ≤ ∑ b ∈ exits.erase a, h b) := by
  constructor
  · intro hall hs ht₁ ht₂ _ a ha
    subst s
    subst t₁
    subst t₂
    have hsingle := hall {a} (Finset.singleton_subset_iff.mpr ha)
    simpa [blueBalance, Finset.sdiff_singleton_eq_erase] using
      (special_iff_singleton_linearized (∑ b ∈ exits.erase a, h b)).mp
        (by simpa [Finset.sdiff_singleton_eq_erase] using hsingle)
  · intro hspecial D hD
    have hDexits : D ⊆ exits := hD.trans hmids
    have hother : 0 ≤ ∑ a ∈ exits \ D, h a :=
      Finset.sum_nonneg fun a ha => hnonneg a (Finset.mem_sdiff.mp ha).1
    have hselected : (∑ a ∈ D, h a) ≤ 2 * (D.card : ℝ) := by
      calc
        (∑ a ∈ D, h a) ≤ ∑ _a ∈ D, (2 : ℝ) :=
          Finset.sum_le_sum fun a ha => hcap a (hD ha)
        _ = 2 * (D.card : ℝ) := by simp [mul_comm]
    have hsplit : (∑ a ∈ D, h a) + (∑ a ∈ exits \ D, h a) =
        ∑ a ∈ exits, h a := by
      rw [add_comm]
      exact Finset.sum_sdiff hDexits
    apply linearized_cut_of_special s t₁ t₂ t₃ D.card
      (∑ a ∈ D, h a) (∑ a ∈ exits \ D, h a) entering
      hother hentering hselected
    · rw [hsplit]
      exact hbalance
    · intro hs ht₁ ht₂ ht₃ hcard
      obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hcard
      simpa [Finset.sdiff_singleton_eq_erase] using
        hspecial hs ht₁ ht₂ ht₃ a (hD (Finset.mem_singleton_self a))

/-- In an integral carrier, failure of the special row means all other
exit load is zero, the selected mid exit has load two, and there is no
entering load. The integer type of `other` is essential here. -/
theorem integral_special_failure_iff
    (selected other entering : ℤ)
    (hother : 0 ≤ other) (hentering : 0 ≤ entering)
    (hcap : selected ≤ 2)
    (hbalance : selected + other - entering = 2) :
    ¬ 1 ≤ other ↔ selected = 2 ∧ other = 0 ∧ entering = 0 := by
  omega

end Msverify.K3.Q2.ProjectionCuts

/-
# DependencyAssembly.lean

Logical case splits used by the live k=3 dependency architecture.

This file deliberately contains no definition, axiom, or proof of joint
selection, Q2, or Conjecture 1. It verifies only that four predicates cover
all positive natural pairs and that a proposition follows from a binary
case split.
-/
import Mathlib

namespace Msverify.K3.Live

/-- Every positive pair `(m,q)` lies in exactly one of the four coarse
regimes used by the live joint-selection program. -/
theorem of_four_positive_regimes (m q : ℕ) (hm : 1 ≤ m) (hq : 1 ≤ q) :
    (m = 1 ∧ q = 1) ∨
      (m = 1 ∧ 2 ≤ q) ∨
      (2 ≤ m ∧ q = 1) ∨
      (2 ≤ m ∧ 2 ≤ q) := by
  by_cases hm1 : m = 1
  · subst m
    by_cases hq1 : q = 1
    · exact Or.inl ⟨rfl, hq1⟩
    · exact Or.inr (Or.inl ⟨rfl, by omega⟩)
  · by_cases hq1 : q = 1
    · exact Or.inr (Or.inr (Or.inl ⟨by omega, hq1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))

/-- A predicate proved in each of the four positive regimes holds for every
positive pair. This is the exact logical shape of the selected JS
case-split architecture. -/
theorem of_four_regime_proofs
    (P : ℕ → ℕ → Prop)
    (h11 : P 1 1)
    (h1q : ∀ q, 2 ≤ q → P 1 q)
    (hm1 : ∀ m, 2 ≤ m → P m 1)
    (hmq : ∀ m q, 2 ≤ m → 2 ≤ q → P m q) :
    ∀ m q, 1 ≤ m → 1 ≤ q → P m q := by
  intro m q hm hq
  rcases of_four_positive_regimes m q hm hq with
      h11' | h1q' | hm1' | hmq'
  · simpa [h11'.1, h11'.2] using h11
  · rcases h1q' with ⟨rfl, hq2⟩
    exact h1q q hq2
  · rcases hm1' with ⟨hm2, rfl⟩
    exact hm1 m hm2
  · exact hmq m q hmq'.1 hmq'.2

/-- Generic divisible/open (or any proposition/complement) case split. -/
theorem of_binary_cases {α : Type*} (R P : α → Prop)
    (hR : ∀ a, R a → P a)
    (hnotR : ∀ a, ¬ R a → P a) :
    ∀ a, P a := by
  intro a
  by_cases h : R a
  · exact hR a h
  · exact hnotR a h

end Msverify.K3.Live

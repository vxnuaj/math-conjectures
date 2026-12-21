/-
Apply the graph version of Theorem 4 and eliminate supplied path weights.
See Aggregate.md for statements and proof.
-/
import Msverify.ExternalInputs.Chain
import Msverify.EstablishedBounds.General
import Msverify.Foundations.RealDecomposition
import Msverify.Question

namespace Msverify.EstablishedBounds

open ExternalInputs

variable {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
variable (tail head : A → V) {k : ℕ} {s : V}

/-- The graph hypothesis is essential. The assertion over arbitrary
families of restricted paths is never assumed. -/
theorem publishedMS4ForDAG {t : Fin (k + 1) → V} (ht : ∀ i, t i ≠ s) :
    PublishedMS4ForDAG tail head s t := by
  intro hdag d w hd hw
  let g := fun i a => ∑ p : DirectedPath tail head s (t i), (d i * w i p) * (p.flow a : ℝ)
  let x := fractionalPathLoad (GraphRoute tail head s t) (graphUsesArc tail head s t) d w
  have dec (i) : PathDecomposition tail head s (t i) (d i) (g i) := by
    refine ⟨fun p => d i * w i p, fun p => mul_nonneg (hd.1 i).le (hw.1 i p), ?_, fun _ => rfl⟩
    rw [← Finset.mul_sum, hw.2, mul_one]
  have load (a) : ∑ i, g i a = x a := by
    unfold x fractionalPathLoad
    apply Finset.sum_congr rfl
    intro i _
    simp only [g, graphUsesArc_indicator, Finset.mul_sum, mul_assoc]
  have hx := fractionalMultiflow_of_pathDecomposition tail head dec load
  obtain ⟨p, hb, he⟩ := morellSkutella4 tail head hdag ht hd hx
  refine ⟨p.weight, p.nonneg, p.sum_weight, fun a => ?_, fun r hr a => ?_⟩
  · simp_rw [integralPathLoad_eq_routingLoad]
    exact hb a
  · rw [integralPathLoad_eq_routingLoad]
    exact he r hr a

/-- Feed aggregate inputs to the original residual-riding bounds. -/
theorem transfer {t : Fin (k + 1) → V} {d : Fin (k + 1) → ℝ} {x : A → ℝ} {e : ℝ}
    (hdag : IsRankedDAG tail head) (ht : ∀ i, t i ≠ s) (hd : ∀ i, 0 < d i)
    (hx : FractionalMultiflow tail head s t d x)
    (h : ∀ g : Fin (k + 1) → A → ℝ,
      (∀ i, PathDecomposition tail head s (t i) (d i) (g i)) →
      PublishedMS4ForDAG tail head s t → HasRoutingWithin tail head s t d g e) :
    ∃ r : Routing tail head s t, ∀ a, |routingLoad tail head d r a - x a| ≤ e := by
  obtain ⟨g, hg, hsum⟩ := hx.exists_pathDecomposition tail head hdag ht (fun i => (hd i).le)
  obtain ⟨r, hr⟩ := h g hg (publishedMS4ForDAG tail head ht)
  exact ⟨r, fun a => by rw [← hsum a]; exact hr a⟩

section General
variable {t : Fin (k + 2) → V} {d : Fin (k + 2) → ℝ} {x : A → ℝ}
    (hdag : IsRankedDAG tail head) (ht : ∀ i, t i ≠ s) (hd : ∀ i, 0 < d i)
    (hs : Antitone d) (hx : FractionalMultiflow tail head s t d x)
include hdag ht hd hs hx

theorem chainTail (hc : PositiveDivisibilityChain (fun i : Fin (k + 1) => d i.succ)) :
    ∃ r : Routing tail head s t, ∀ a, |routingLoad tail head d r a - x a| ≤ d 0 := by
  apply transfer tail head hdag ht hd hx
  exact fun g hg => conjectureOne_of_chainTail tail head s t d g hdag hd hs hg hc

theorem residual :
    ∃ r : Routing tail head s t, ∀ a, |routingLoad tail head d r a - x a| ≤
      d 0 + ∑ j : Fin k, (d j.succ.castSucc - bottomUpRounded d j.succ.castSucc) := by
  apply transfer tail head hdag ht hd hx
  exact fun g => generalResidualBound tail head s t d g hdag hd hs

theorem additive :
    ∃ r : Routing tail head s t, ∀ a, |routingLoad tail head d r a - x a| ≤
      d 0 + ∑ j : Fin k, d j.succ.succ := by
  apply transfer tail head hdag ht hd hx
  exact fun g => generalAdditiveBound tail head s t d g hdag hd hs

end General

section Three
variable {t : Fin 3 → V} {d : Fin 3 → ℝ} {x : A → ℝ}
    (hdag : IsRankedDAG tail head) (ht : ∀ i, t i ≠ s) (hd : ∀ i, 0 < d i)
    (hs : Antitone d) (hx : FractionalMultiflow tail head s t d x)
include hdag ht hd hs hx

theorem three_divisible (hdvd : RealDivides (d 2) (d 1)) :
    ∃ r : Routing tail head s t, ∀ a, |routingLoad tail head d r a - x a| ≤ d 0 := by
  apply chainTail tail head hdag ht hd hs hx
  refine ⟨fun i => hd _, realDivides_all_of_adjacent _ ?_⟩
  intro i
  fin_cases i
  exact hdvd

theorem three_necessary (hfail : C1.Fails tail head s t d x) :
    ¬ RealDivides (d 2) (d 1) := by
  intro hdiv
  obtain ⟨r, hr⟩ := three_divisible tail head hdag ht hd hs hx hdiv
  obtain ⟨a, ha⟩ := hfail r
  rw [C1.largest_eq_of_sorted hs] at ha
  rcases ha with h | h <;> linarith [abs_le.mp (hr a)]

theorem three_parameterized (z : ℤ) (b : ℝ)
    (hz : 1 ≤ z) (hb : 0 < b) (hu : (z : ℝ) * b ≤ d 1) (hv : b ≤ d 2) :
    ∃ r : Routing tail head s t, ∀ a, |routingLoad tail head d r a - x a| ≤
      d 0 + (d 1 - (z : ℝ) * b) + (d 2 - b) := by
  apply transfer tail head hdag ht hd hx
  exact fun g hg => k3ParameterizedBound tail head s t d g z b hdag hd hs hg hz hb hu hv

theorem three_multiplier (q : ℕ) (hq : 1 ≤ q) :
    ∃ r : Routing tail head s t, ∀ a, |routingLoad tail head d r a - x a| ≤
      d 0 + (d 1 + d 2 - ((q : ℝ) + 1) * min (d 2) (d 1 / q)) := by
  apply transfer tail head hdag ht hd hx
  exact fun g => k3ForEveryQ tail head s t d g q hq hdag hd hs

theorem three_remainder :
    ∃ r : Routing tail head s t, ∀ a, |routingLoad tail head d r a - x a| ≤
      d 0 + (d 1 - (⌊d 1 / d 2⌋ : ℝ) * d 2) := by
  apply transfer tail head hdag ht hd hx
  exact fun g => k3WithinFloorRemainder tail head s t d g hdag hd hs

theorem three_strict :
    ∃ r : Routing tail head s t, ∀ a, |routingLoad tail head d r a - x a| < d 0 + d 2 := by
  obtain ⟨g, hg, hsum⟩ := hx.exists_pathDecomposition tail head hdag ht (fun i => (hd i).le)
  obtain ⟨r, hr⟩ := k3StrictlyWithinDmin tail head s t d g hdag hd hs hg
    (publishedMS4ForDAG tail head ht)
  exact ⟨r, fun a => by rw [← hsum a]; exact hr a⟩

theorem three_sharp :
    ∃ r : Routing tail head s t, ∀ a, |routingLoad tail head d r a - x a| ≤
      d 0 + d 2 / ((⌊d 1 / d 2⌋ : ℝ) + 2) := by
  apply transfer tail head hdag ht hd hx
  exact fun g => k3WithinSharpFloor tail head s t d g hdag hd hs

theorem three_third :
    ∃ r : Routing tail head s t, ∀ a, |routingLoad tail head d r a - x a| ≤
      d 0 + d 2 / 3 := by
  apply transfer tail head hdag ht hd hx
  exact fun g => k3WithinDminThird tail head s t d g hdag hd hs

end Three

end Msverify.EstablishedBounds

namespace Msverify.C1
open EstablishedBounds

theorem sorted_two : SortedAt 2 := by
  intro V A fv fa ev ea tail head s t d x hdag ht hd hs hx
  apply transfer tail head hdag ht hd hx
  exact fun g => conjectureOne_k2 tail head s t d g hdag hd hs

theorem two : At 2 := at_of_sorted sorted_two

theorem no_two_counterexample : ¬ CounterexampleAt 2 :=
  fun h => (counterexampleAt_iff 2).mp h two

end Msverify.C1

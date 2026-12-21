/-
Fixed-graph extension from integer demands and integer aggregate flows to
the positive real input of Morell and Skutella's equation (1).
-/
import Msverify.ExternalInputs.Planar.Density.Limit
import Msverify.Foundations.RealDecomposition

namespace Msverify.Planar

open Finset Filter Topology

variable {V A : Type*} {k : ℕ} [Fintype A] [DecidableEq A] [DecidableEq V]
variable {tail head : A → V} {s : V} {t : Fin k → V}
variable {d : Fin k → ℝ} {x : A → ℝ}

namespace Density

/-- Cast the same weighted paths to reals to use their checked divergence
identity, then reflect the resulting balance equality back into integers. -/
theorem integral_of_paths
    (u : ∀ i, DirectedPath tail head s (t i) → ℤ)
    (hu : ∀ i p, 0 ≤ u i p) :
    IntegralMultiflow tail head s t (fun i => ∑ p, u i p)
      (fun a => ∑ i, ∑ p, u i p * p.flow a) := by
  let b := fun i => ∑ p, u i p
  let z := fun a => ∑ i, ∑ p, u i p * p.flow a
  let g := fun i a => ∑ p, (u i p : ℝ) * (p.flow a : ℝ)
  have hdec : ∀ i, PathDecomposition tail head s (t i) (b i : ℝ) (g i) := by
    intro i
    exact ⟨fun p => (u i p : ℝ), fun p => Int.cast_nonneg (hu i p),
      (Int.cast_sum _ _).symm, fun _ => rfl⟩
  have hsum : ∀ a, ∑ i, g i a = (z a : ℝ) := by
    intro a
    simp [g, z]
  have hf := fractionalMultiflow_of_pathDecomposition tail head hdec hsum
  refine ⟨fun a => ?_, fun v => ?_⟩
  · change 0 ≤ z a
    exact_mod_cast (show 0 ≤ (z a : ℝ) from hf.1 a)
  · have h := hf.2 v
    rw [div_intCast] at h
    apply (Int.cast_inj (α := ℝ)).mp
    rw [h]
    simp [multiflowBalance, realEndpointBalance, intMultiflowBalance, endpointBalance, b]

/-- Preserve nonnegative path weights and strictly positive class totals.
In particular, paths with zero weight stay at zero. -/
theorem count_pos {J : Type*} [Fintype J] {w : J → ℝ}
    (hw : ∀ j, 0 ≤ w j) (hp : 0 < ∑ j, w j) (n : ℕ) :
    0 < ∑ j, count n (w j) := by
  obtain ⟨j, hj, hjp⟩ := (sum_pos_iff_of_nonneg (fun j _ => hw j)).mp hp
  have hc : 0 < (n + 1 : ℝ) := by positivity
  exact sum_pos' (fun k _ => Int.ceil_nonneg (mul_nonneg hc.le (hw k)))
    ⟨j, hj, Int.ceil_pos.mpr (mul_pos hc hjp)⟩

end Density

open Density

/-- On this fixed graph with fixed source and terminals, it suffices
to handle all positive integer demands and all integer aggregate flows.
No planarity condition is needed for the implication. -/
theorem good_of_integer [Fintype V] [NeZero k]
    (ha : C1.Acyclic tail head) (ht : Function.Injective t) (hne : ∀ i, t i ≠ s)
    (hd : ∀ i, 0 < d i) (hx : C1.EquationOne tail head s t d x)
    (h : ∀ (b : Fin k → ℤ) (z : A → ℤ), (∀ i, 0 < b i) →
      IntegralMultiflow tail head s t b z →
      C1.Good tail head s t (fun i => (b i : ℝ)) (fun a => (z a : ℝ))) :
    C1.Good tail head s t d x := by
  obtain ⟨g, hg, hsum⟩ := FractionalMultiflow.exists_pathDecomposition tail head
    ((C1.equationOne_iff ht hne).mp hx) ((C1.ranked_iff_acyclic _ _).mpr ha)
    hne (fun i => (hd i).le)
  unfold PathDecomposition at hg
  choose w hw hm hl using hg
  let u := fun n i p => count n (w i p)
  let b := fun n i => ∑ p, u n i p
  let z := fun n a => ∑ i, ∑ p, u n i p * p.flow a
  refine good_limit (fun n i => (b n i : ℝ)) (fun n a => (z n a : ℝ))
    (fun n => (n + 1 : ℝ)) (fun n => by positivity) ?_ ?_ ?_
  · intro i
    rw [← hm i]
    simp only [b, u, Int.cast_sum, sum_div]
    exact tendsto_finsetSum _ (fun p _ => count_limit (w i p))
  · intro a
    rw [← hsum a]
    simp only [z, u, Int.cast_sum, Int.cast_mul, sum_div, ← div_mul_eq_mul_div, hl]
    exact tendsto_finsetSum _ (fun i _ =>
      tendsto_finsetSum _ (fun p _ => (count_limit (w i p)).mul_const _))
  · intro n
    refine h (b n) (z n) (fun i => count_pos (hw i) (by rw [hm]; exact hd i) n)
      (integral_of_paths (u n) ?_)
    intro i p
    exact Int.ceil_nonneg (mul_nonneg (by positivity) (hw i p))

end Msverify.Planar

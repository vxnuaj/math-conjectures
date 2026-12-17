/-
# IntegralPathDecomposition.lean — unit decomposition on a finite DAG

This is the self-contained integral path-decomposition lemma required by
Stage 3's units-of-n theorem.  It repeatedly uses the already verified
positive-path extraction theorem and proves termination by induction on the
integer source value.  No decomposition axiom is introduced.
-/
import Msverify.Shared.DAGPathExtraction

namespace Msverify

variable {V A : Type*} [Fintype V] [Fintype A]
variable [DecidableEq V] [DecidableEq A]
variable (tail head : A → V)

/-- Aggregate integer indicator of a finite list of stored paths. -/
def pathListFlow {s t : V}
    (paths : List (DirectedPath tail head s t)) (a : A) : ℤ :=
  (paths.map fun p => p.flow a).sum

omit [Fintype V] [Fintype A] [DecidableEq V] in
@[simp]
theorem pathListFlow_nil {s t : V} (a : A) :
    pathListFlow tail head ([] : List (DirectedPath tail head s t)) a = 0 :=
  rfl

omit [Fintype V] [Fintype A] [DecidableEq V] in
@[simp]
theorem pathListFlow_cons {s t : V}
    (p : DirectedPath tail head s t)
    (paths : List (DirectedPath tail head s t)) (a : A) :
    pathListFlow tail head (p :: paths) a =
      p.flow a + pathListFlow tail head paths a := by
  simp [pathListFlow]

omit [Fintype V] [Fintype A] [DecidableEq V] in
theorem pathListFlow_nonneg {s t : V}
    (paths : List (DirectedPath tail head s t)) (a : A) :
    0 ≤ pathListFlow tail head paths a := by
  induction paths with
  | nil => simp
  | cons p rest ih =>
      rw [pathListFlow_cons]
      exact add_nonneg (p.flow_nonneg a) ih

omit [Fintype V] [Fintype A] [DecidableEq V] in
theorem pathListFlow_le_length {s t : V}
    (paths : List (DirectedPath tail head s t)) (a : A) :
    pathListFlow tail head paths a ≤ (paths.length : ℤ) := by
  induction paths with
  | nil => simp
  | cons p rest ih =>
      rw [pathListFlow_cons]
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
      have hp := p.flow_le_one a
      omega

omit [Fintype V] [Fintype A] in
theorem endpointBalance_succ_sub_one
    (s t v : V) (k : ℕ) :
    endpointBalance s t ((k + 1 : ℕ) : ℤ) v -
        endpointBalance s t 1 v =
      endpointBalance s t (k : ℤ) v := by
  unfold endpointBalance
  split_ifs <;> omega

/-- A nonnegative integral `s`--`t` flow of natural value `k` on a finite
ranked DAG is exactly a sum of `k` unit path indicators. -/
theorem exists_integral_st_path_decomposition
    {s t : V} (hst : t ≠ s)
    (hdag : IsRankedDAG tail head)
    (k : ℕ) (flow : A → ℤ)
    (hflow_nonneg : ∀ a, 0 ≤ flow a)
    (hflow_div :
      ∀ v, div tail head flow v =
        endpointBalance s t (k : ℤ) v) :
    ∃ paths : List (DirectedPath tail head s t),
      paths.length = k ∧
      ∀ a, flow a = pathListFlow tail head paths a := by
  induction k generalizing flow with
  | zero =>
      have hdivzero : ∀ v, div tail head flow v = 0 := by
        intro v
        simpa [endpointBalance] using hflow_div v
      have hzero :=
        nonnegative_zero_div_eq_zero tail head hdag hflow_nonneg hdivzero
      refine ⟨[], rfl, ?_⟩
      intro a
      rw [hzero]
      rfl
  | succ k ih =>
      let terminal : Fin 1 → V := fun _ => t
      let demand : Fin 1 → ℤ := fun _ => ((k + 1 : ℕ) : ℤ)
      have hdemand : ∀ i, 0 < demand i := by
        intro i
        dsimp [demand]
        omega
      have hterminal : ∀ i, terminal i ≠ s := by
        intro i
        exact hst
      have hmulti :
          IntegralMultiflow tail head s terminal demand flow := by
        constructor
        · exact hflow_nonneg
        · intro v
          rw [hflow_div v]
          simp [intMultiflowBalance, terminal, demand,
            Fin.sum_univ_one]
      obtain ⟨p, hppositive⟩ :=
        exists_positive_directedPath tail head hdag hdemand
          hterminal hmulti 0
      let residual : A → ℤ := subtractPath tail head flow p
      have hresidual_nonneg : ∀ a, 0 ≤ residual a :=
        fun a => subtractPath_nonneg tail head hflow_nonneg
          p hppositive a
      have hresidual_div :
          ∀ v, div tail head residual v =
            endpointBalance s t (k : ℤ) v := by
        intro v
        dsimp [residual]
        rw [div_subtractPath, hflow_div,
          endpointBalance_succ_sub_one]
      obtain ⟨rest, hrestLength, hrestFlow⟩ :=
        ih residual hresidual_nonneg hresidual_div
      refine ⟨p :: rest, by simp [hrestLength], ?_⟩
      intro a
      have hresidualEq :
          residual a = flow a - p.flow a := rfl
      rw [pathListFlow_cons, ← hrestFlow a, hresidualEq]
      omega

/-- A nonnegative integer unit flow on a finite ranked DAG is exactly one
stored path, not merely a flow containing a path. -/
theorem exists_directedPath_eq_integerUnitFlow
    {s t : V} (hst : t ≠ s)
    (hdag : IsRankedDAG tail head)
    (flow : A → ℤ)
    (hnonneg : ∀ a, 0 ≤ flow a)
    (hdiv : ∀ v,
      div tail head flow v = endpointBalance s t 1 v) :
    ∃ p : DirectedPath tail head s t, ∀ a, flow a = p.flow a := by
  obtain ⟨paths, hlength, hflow⟩ :=
    exists_integral_st_path_decomposition tail head hst hdag 1 flow
      hnonneg (by simpa using hdiv)
  cases paths with
  | nil => simp at hlength
  | cons p rest =>
      cases rest with
      | nil =>
          refine ⟨p, ?_⟩
          intro a
          simpa using hflow a
      | cons p' rest =>
          simp at hlength

end Msverify

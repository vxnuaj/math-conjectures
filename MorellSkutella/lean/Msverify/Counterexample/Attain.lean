/- A matching upper bound for the directed realization of Figure 2 in
Bérczi, Liu, Reis and Tarnawski, arXiv:2608.13983v1, §7. -/
import Msverify.Counterexample.Graph

namespace Msverify.BLRT

open Node Kind

variable {k : ℕ}

private def viaHub (i : Fin k) (b : Bool) (j : Fin (k+1)) :
    DirectedPath tail head source (sink (center j)) := by
  refine ⟨[side i b start, side i b stem, side i b visit, last j], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [side, last, tail, head, center]

/-- Route both outer demands directly. Each middle demand uses its true
side. The extra central demand uses the true side of the first gadget. -/
private def witness (first : Fin k) : Routing tail head (source (k := k)) sink
  | .inl (i,b) => by
    refine ⟨[side i b start, side i b short], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [side, tail, head, outer]
  | .inr (.inl i) => by
    refine ⟨[side i true start, side i true stem, side i true cross, side i true middle],
      ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [side, tail, head, mid]
  | .inr (.inr j) =>
    Fin.cases (viaHub first true 0) (fun i => viaHub i false i.succ) j

/-- A single routing realizes the upper bound on all side and final arcs. -/
theorem attain (hk : 3 ≤ k) :
    ∃ r : Routing tail head (source (k := k)) sink,
      ∀ a, |routingLoad tail head demand r a - x a| ≤ gap k := by
  let first : Fin k := ⟨0, by omega⟩
  have h : (3 : ℝ) ≤ k := by exact_mod_cast hk
  refine ⟨witness first, ?_⟩
  rintro (⟨i,b,e⟩|j)
  · cases b <;> cases e <;>
      simp [routingLoad, Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_succ,
        demand, witness, viaHub, DirectedPath.flow, arcListFlow, side, last, x, mul_ite,
        abs_le, D, M, gap] <;>
      (try split_ifs) <;> (try constructor) <;> linarith
  · have hz : ∀ i : Fin k, (0 : Fin (k+1)) ≠ i.succ := fun i => (Fin.succ_pos i).ne
    cases j using Fin.cases <;>
      simp [routingLoad, Fintype.sum_sum_type, Fin.sum_univ_succ, demand, witness,
        viaHub, DirectedPath.flow, arcListFlow, side, last, x, mul_ite, hz, gap] <;> linarith

end Msverify.BLRT

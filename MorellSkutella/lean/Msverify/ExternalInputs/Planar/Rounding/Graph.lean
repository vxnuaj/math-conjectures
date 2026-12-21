/-
Application of the selection theorem to an ordered path decomposition.
See Traub, Vargas Koch and Zenklusen, arXiv:2308.02651v1,
proof of Theorem 1.7 on p. 10.
-/
import Msverify.ExternalInputs.Planar.Rounding.Interval

namespace Msverify.Planar

open Finset

variable {V A J : Type*} {k : ℕ} {tail head : A → V} {s : V} {t : Fin k → V}
variable {d : Fin k → ℝ} {x : A → ℝ}

private theorem relabel {i i' : Fin k} (h : i' = i)
    (p : DirectedPath tail head s (t i')) :
    ∃ q : DirectedPath tail head s (t i), q.arcs = p.arcs := by
  subst i
  exact ⟨p, rfl⟩

/-- The input to this step is a decomposition into actual paths of the
original graph. Its order has non-interleaving terminal classes, and each
arc occurs on a circular interval up to whole terminal classes. -/
theorem good_of_ordered [Fintype J] [LinearOrder J] [NeZero k] [DecidableEq A]
    (label : J → Fin k) (w : J → ℝ)
    (p : ∀ j, DirectedPath tail head s (t (label j)))
    (hd : ∀ i, 0 < d i) (hw : ∀ j, 0 ≤ w j)
    (hm : ∀ i, ∑ j with label j = i, w j = d i)
    (hx : ∀ a, ∑ j with a ∈ (p j).arcs, w j = x a)
    (hn : NonInterleaving label)
    (ha : ∀ a, ∃ T, Circular T ∧
      UpToBlocks label (univ.filter fun j => a ∈ (p j).arcs) T) :
    C1.Good tail head s t d x := by
  have hle : ∀ i, d i ≤ C1.largest d := fun i => le_sup' d (mem_univ i)
  have hD : 0 ≤ C1.largest d := (hd 0).le.trans (hle 0)
  obtain ⟨r, hr, hbound⟩ := weighted_partition hn hw hd hm hD hle
  choose q hq using fun i => relabel (hr i) (p (r i))
  refine ⟨q, fun a => ?_⟩
  obtain ⟨T, hT, he⟩ := ha a
  have h := hbound _ T hT he
  have load : routingLoad tail head d q a =
      ∑ i, (if r i ∈ univ.filter (fun j => a ∈ (p j).arcs) then d i else 0) := by
    apply sum_congr rfl
    intro i _
    rw [DirectedPath.flow, arcListFlow_eq_indicator (q i).arc_nodup, hq i]
    by_cases e : a ∈ (p (r i)).arcs <;> simp [e]
  rw [hx a, ← load, abs_le] at h
  constructor <;> linarith only [h.1, h.2]

end Msverify.Planar

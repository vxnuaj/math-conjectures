/- Graph consequences of the antichain and pair overlap bounds. See GraphOverlap.md. -/
import Msverify.EstablishedBounds.Structural
import Msverify.Foundations.RealDecomposition

namespace Msverify.EstablishedBounds

variable {V A J : Type*} [Fintype V] [Fintype A] [Fintype J] [DecidableEq V] [DecidableEq A]
variable {tail head : A → V} {s : V} {t : J → V} {d : J → ℝ} {f : J → A → ℝ}

def onArc (tail head : A → V) (s : V) (t : J → V) (i : J)
    (p : DirectedPath tail head s (t i)) (a : A) : Bool := decide (a ∈ p.arcs)

omit [Fintype V] [DecidableEq V] in
theorem load_eq (w : ∀ i, DirectedPath tail head s (t i) → ℝ)
    (hr : ∀ i a, f i a = ∑ p, w i p * (p.flow a : ℝ)) (a : A) :
    rawRouteLoad _ (onArc tail head s t) w a = ∑ i, f i a := by
  apply Finset.sum_congr rfl
  intro i _
  rw [hr]
  apply Finset.sum_congr rfl
  intro p _
  by_cases ha : a ∈ p.arcs
  · simp [onArc, ha, (p.flow_eq_one_iff_mem a).mpr ha]
  · simp [onArc, ha, (p.flow_eq_zero_iff_not_mem a).mpr ha]

omit [Fintype V] [DecidableEq V] in
theorem positive_path (w : ∀ i, DirectedPath tail head s (t i) → ℝ)
    (hn : ∀ i p, 0 ≤ w i p) (hs : ∀ i, ∑ p, w i p = d i)
    (hr : ∀ i a, f i a = ∑ p, w i p * (p.flow a : ℝ))
    (a b : A) (hl : ∑ i, d i < (∑ i, f i a) + ∑ i, f i b) :
    ∃ i, ∃ p : DirectedPath tail head s (t i), 0 < w i p ∧ a ∈ p.arcs ∧ b ∈ p.arcs ∧
      ∀ e ∈ p.arcs, 0 < ∑ j, f j e := by
  rw [← load_eq w hr a, ← load_eq w hr b] at hl
  obtain ⟨i,p,hp,huse⟩ :=
    overlap_of_load_sum_gt _ (onArc tail head s t) d w a b ⟨hn,hs⟩ hl
  simp only [RouteUsesBoth, onArc, decide_eq_true_eq] at huse
  refine ⟨i,p,hp,huse.1,huse.2,fun e he => ?_⟩
  have hw (j : J) (r : DirectedPath tail head s (t j)) :
      0 ≤ w j r * (r.flow e : ℝ) :=
    mul_nonneg (hn j r) (by exact_mod_cast r.flow_nonneg e)
  have hf (j : J) : 0 ≤ f j e := by
    rw [hr]
    exact Finset.sum_nonneg (fun r _ => hw j r)
  have hpos : 0 < f i e := by
    rw [hr]
    apply lt_of_lt_of_le _ (Finset.single_le_sum (fun r _ => hw i r) (Finset.mem_univ p))
    simpa [(p.flow_eq_one_iff_mem e).mpr he] using hp
  exact hpos.trans_le (Finset.single_le_sum (fun j _ => hf j) (Finset.mem_univ i))

end Msverify.EstablishedBounds

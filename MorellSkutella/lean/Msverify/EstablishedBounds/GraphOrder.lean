/- The graph consequences of B12–B13. See GraphOverlap.md. -/
import Msverify.EstablishedBounds.GraphOverlap
import Msverify.K3.Core.ChainLemma
import Msverify.OneDemand

namespace Msverify.EstablishedBounds

variable {V A J : Type*} [Fintype V] [Fintype A] [Fintype J] [DecidableEq V] [DecidableEq A]
variable {tail head : A → V} {s : V} {t : J → V} {d : J → ℝ} {x : A → ℝ}

/-- No directed path, regardless of endpoints, contains two distinct members. -/
def GraphAntichain (tail head : A → V) (S : Finset A) : Prop :=
  ∀ ⦃a⦄, a ∈ S → ∀ ⦃b⦄, b ∈ S → a ≠ b →
    ∀ (u v : V) (p : DirectedPath tail head u v), ¬ (a ∈ p.arcs ∧ b ∈ p.arcs)

theorem aggregate_weights (hdag : IsRankedDAG tail head) (ht : ∀ i, t i ≠ s)
    (hd : ∀ i, 0 < d i) (hx : FractionalMultiflow tail head s t d x) :
    ∃ (f : J → A → ℝ) (w : ∀ i, DirectedPath tail head s (t i) → ℝ),
      (∀ i p, 0 ≤ w i p) ∧ (∀ i, ∑ p, w i p = d i) ∧
      (∀ i a, f i a = ∑ p, w i p * (p.flow a : ℝ)) ∧ (∀ a, ∑ i, f i a = x a) := by
  obtain ⟨f,hf,he⟩ := hx.exists_pathDecomposition tail head hdag ht (fun i => (hd i).le)
  unfold PathDecomposition at hf
  choose w hn hs hr using hf
  exact ⟨f,w,hn,hs,hr,he⟩

theorem graph_antichain [Nonempty J] (hdag : IsRankedDAG tail head) (ht : ∀ i, t i ≠ s)
    (hd : ∀ i, 0 < d i) (hx : FractionalMultiflow tail head s t d x)
    (S : Finset A) (hS : GraphAntichain tail head S) (c : ℝ) (hc : 0 < c)
    (hh : ∀ a ∈ S, c < x a) :
    (S.card : ℝ) < (∑ i, d i) / c ∧ S.card < ⌈(∑ i, d i) / c⌉₊ := by
  obtain ⟨f,w,hn,hs,hr,he⟩ := aggregate_weights hdag ht hd hx
  have hi : PairwiseIncomparableOnRoutes _ (onArc tail head s t) S := by
    intro a ha b hb hab i p
    simpa [onArc] using hS ha hb hab s (t i) p
  have hb := heavy_pairwise_incomparable_ratio_bound _ (onArc tail head s t)
    d w S c ⟨hn,hs⟩ hi Finset.univ_nonempty hd hc (fun a ha => by
      rw [load_eq w hr, he]
      exact hh a ha)
  exact ⟨hb, Nat.lt_ceil.mpr hb⟩

/-- A counterexample to the archived ratio inequality with an unrestricted
threshold. Division by zero in Lean is totalized. -/
theorem ratio_failure (c : ℝ) (hc : c ≤ 0) :
    let f : Unit → Bool := fun _ => false
    let g : Unit → Bool := fun _ => true
    let t : Fin 1 → Bool := fun _ => true
    let d : Fin 1 → ℝ := fun _ => 1
    let x : Unit → ℝ := fun _ => 1
    let S : Finset Unit := ∅
    C1.Acyclic f g ∧ Function.Injective t ∧ (∀ i, t i ≠ false) ∧
      C1.EquationOne f g false t d x ∧ GraphAntichain f g S ∧
      (∀ a ∈ S, c < x a) ∧ ¬ ((S.card : ℝ) < (∑ i, d i) / c) := by
  obtain ⟨ha,hi,ht,hx⟩ := C1.single_arc_input 1 one_pos
  refine ⟨ha,hi,ht,hx,by simp [GraphAntichain],by simp,?_⟩
  simp only [Finset.card_empty, Nat.cast_zero, not_lt]
  exact div_nonpos_of_nonneg_of_nonpos (by positivity) hc

/-- For every qualifying pair, find a whole path in positive support. -/
def ConnectedInOrder (tail head : A → V) (s : V) (t : J → V) (x : A → ℝ)
    (H : A → Prop) : Prop :=
  (∀ a, ¬ ArcPrecedes tail head a a) ∧
  (∀ a b c, ArcPrecedes tail head a b → ArcPrecedes tail head b c → ArcPrecedes tail head a c) ∧
  ∀ a b, H a → H b → a ≠ b →
    (ArcPrecedes tail head a b ∨ ArcPrecedes tail head b a) ∧
    ∃ i, ∃ p : DirectedPath tail head s (t i),
      a ∈ p.arcs ∧ b ∈ p.arcs ∧ ∀ e ∈ p.arcs, 0 < x e

theorem graph_order (hdag : IsRankedDAG tail head) (ht : ∀ i, t i ≠ s)
    (hd : ∀ i, 0 < d i) (hx : FractionalMultiflow tail head s t d x)
    (c : ℝ) (hc : ∑ i, d i ≤ 2*c) :
    ConnectedInOrder tail head s t x (fun a => c < x a) := by
  obtain ⟨f,w,hn,hs,hr,he⟩ := aggregate_weights hdag ht hd hx
  refine ⟨arcPrecedes_irrefl hdag,arcPrecedes_trans,?_⟩
  intro a b ha hb hab
  obtain ⟨i,p,_,hpa,hpb,hpos⟩ := positive_path w hn hs hr a b (by
    rw [he, he]
    linarith)
  refine ⟨p.arcPrecedes_comparable hpa hpb hab,i,p,hpa,hpb,fun e h => ?_⟩
  rw [← he]
  exact hpos e h

theorem heavy_half_order (hdag : IsRankedDAG tail head) (ht : ∀ i, t i ≠ s)
    (hd : ∀ i, 0 < d i) (hx : FractionalMultiflow tail head s t d x) :
    ConnectedInOrder tail head s t x (fun a => (∑ i, d i) / 2 < x a) :=
  graph_order hdag ht hd hx _ (by linarith)

theorem two_heavy_order {t : Fin 2 → V} {d : Fin 2 → ℝ}
    (hdag : IsRankedDAG tail head) (ht : ∀ i, t i ≠ s)
    (hd : ∀ i, 0 < d i) (hx : FractionalMultiflow tail head s t d x) :
    ConnectedInOrder tail head s t x (fun a => C1.largest d < x a) := by
  apply graph_order hdag ht hd hx
  have hb (i : Fin 2) : d i ≤ C1.largest d :=
    Finset.le_sup' d (Finset.mem_univ i)
  rw [Fin.sum_univ_two]
  linarith [hb 0,hb 1]

theorem largest_antichain {k : ℕ} [NeZero k] {t : Fin k → V} {d : Fin k → ℝ}
    (hdag : IsRankedDAG tail head) (ht : ∀ i, t i ≠ s)
    (hd : ∀ i, 0 < d i) (hx : FractionalMultiflow tail head s t d x)
    (S : Finset A) (hS : GraphAntichain tail head S)
    (hh : ∀ a ∈ S, C1.largest d < x a) :
    S.card < ⌈(∑ i, d i) / C1.largest d⌉₊ :=
  (graph_antichain hdag ht hd hx S hS _ ((hd 0).trans_le
    (Finset.le_sup' d (Finset.mem_univ 0))) hh).2

omit [Fintype V] [Fintype A] [DecidableEq V] in
theorem must_cover {k : ℕ} [NeZero k] {t : Fin k → V} {d : Fin k → ℝ}
    (p : Routing tail head s t)
    (hl : ∀ a, x a - C1.largest d ≤ routingLoad tail head d p a)
    (a : A) (hh : C1.largest d < x a) : ∃ i, a ∈ (p i).arcs := by
  by_contra! h
  have hz : routingLoad tail head d p a = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    simp [((p i).flow_eq_zero_iff_not_mem a).mpr (h i)]
  exact (sub_pos.mpr hh).not_ge ((hl a).trans_eq hz)

end Msverify.EstablishedBounds

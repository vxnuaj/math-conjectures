/-
Graph witnesses for B10x. The numeric targets are from the archived
TheoremF.md §7. The controls below instantiate the actual grid rounds
and paths, including alternatives after the same first-stage choice.
-/
import Msverify.EstablishedBounds.TheoremFGraph

namespace Msverify.EstablishedBounds.TheoremF.Controls

open K3Instance hiding c
open K3FractionalFlow
noncomputable section

inductive Test where
  | width | nearest | boundary | gap
  deriving DecidableEq

inductive Vertex where
  | s | t₁ | t₂ | t₃
  deriving DecidableEq, Fintype

inductive Arc where
  | a | b | c | d
  deriving DecidableEq, Fintype

open Test Vertex Arc

def src (_ : Arc) := s

def dst (T : Test) : Arc → Vertex
  | a => if T = gap then t₁ else t₃
  | b => t₁
  | c => t₂
  | d => t₃

private theorem arcs : (Finset.univ : Finset Arc) = {a,b,c,d} := by
  ext e
  cases e <;> simp

def vec {α : Type} (x y z : α) (i : Commodity3) : α :=
  if i.val = 0 then x else if i.val = 1 then y else z

def row {α : Type} (A B C D : α) : Arc → α
  | a => A
  | b => B
  | c => C
  | d => D

def demands : Test → Commodity3 → ℝ
  | width => vec (9/4) (3/2) 1
  | nearest => vec 2 (19/10) 1
  | boundary => vec (6/5) (6/5) 1
  | gap => vec (7/2) (7/2) 1

def K (T : Test) : K3Instance src (dst T) where
  source := s
  terminal := vec t₁ t₂ t₃
  demand := demands T
  dag := by
    refine ⟨fun p => if p = s then 0 else 1, ?_⟩
    intro e
    cases T <;> cases e <;> decide
  terminal_ne_source := by intro i; fin_cases i <;> decide
  demand_pos := by intro i; cases T <;> fin_cases i <;> norm_num [demands, vec]
  demand_order₁₂ := by cases T <;> norm_num [demands, vec]
  demand_order₂₃ := by cases T <;> norm_num [demands, vec]

def x : Test → Commodity3 → Arc → ℝ
  | width => vec (row 0 (9/4) 0 0) (row 0 0 (3/2) 0) (row (4/5) 0 0 (1/5))
  | nearest => vec (row 0 2 0 0) (row 0 0 (19/10) 0) (row (4/5) 0 0 (1/5))
  | boundary => vec (row 0 (6/5) 0 0) (row 0 0 (6/5) 0) (row (1/10) 0 0 (9/10))
  | gap => vec (row (7/5) (21/10) 0 0) (row 0 0 (7/2) 0) (row 0 0 0 1)

def X (T : Test) : K3FractionalFlow src (dst T) (K T) where
  commodity := x T
  nonneg := by
    intro i e
    cases T <;> fin_cases i <;> cases e <;> norm_num [x, row, vec]
  divergence := by
    intro i p
    cases T <;> fin_cases i <;> cases p <;>
      simp [div, arcs, Finset.sum_filter, realEndpointBalance, src, dst, x, row, vec, K,
        demands] <;> norm_num

theorem open_regime (T : Test) : (K T).OpenRegime := by
  cases T <;> norm_num [OpenRegime, rho2, e2, m, d2, d3, K, demands, vec]

theorem grid_m (T : Test) : (K T).m = if T = gap then 3 else 1 := by
  cases T <;> simp [K3Instance.m, d2, d3, K, demands, vec] <;> norm_num

theorem grid_q (T : Test) : (K T).q = if T = width ∨ T = nearest then 2 else 1 := by
  cases T <;> simp [q, e2, m, d1, d2, d3, K, demands, vec] <;> norm_num

theorem xp (T : Test) :
    (X T).roundedAggregate = match T with
      | width | nearest => row (4/5) 2 1 (1/5)
      | boundary => row (1/10) 1 1 (9/10)
      | gap => row (6/5) (9/5) 3 1 := by
  funext e
  cases T <;> cases e <;> norm_num [roundedAggregate, normalized, X, x, row, vec,
    e1, q, e2, m, d1, d2, d3, K, demands]

def pick (T : Test) (up : Bool) : Commodity3 → Arc :=
  vec (if T = gap ∧ up then a else b) c (if T ≠ gap ∧ up then a else d)

def paths (T : Test) (up : Bool) : Routing src (dst T) (K T).source (K T).terminal :=
  fun i =>
    { arcs := [pick T up i]
      arcs_ne_nil := by simp
      arc_nodup := by simp
      start_eq := rfl
      end_eq := by cases T <;> cases up <;> fin_cases i <;> rfl
      chain := by simp
      vertex_nodup := by cases T <;> cases up <;> fin_cases i <;> decide }

def zGrid (T : Test) (up : Bool) : Arc → ℤ :=
  match T with
  | width | nearest => if up then row 1 2 1 0 else row 0 2 1 1
  | boundary => if up then row 1 1 1 0 else row 0 1 1 1
  | gap => row 1 2 3 1

def gGrid (T : Test) (up : Bool) : Arc → ℤ :=
  match T with
  | width | nearest => row 0 2 1 0
  | boundary => row 0 1 1 0
  | gap => if up then row 1 0 1 0 else row 0 1 1 0

def leaf (T : Test) (up : Bool) : GraphLeaf (X T) where
  route := paths T up
  z := zGrid T up
  g := gGrid T up
  first := by
    intro e
    rw [xp]
    cases T <;> cases up <;> cases e <;>
      norm_num [K, d3, vec, row, demands, zGrid]
  first_balance := by
    intro p
    unfold lowerSupply
    rw [grid_m, grid_q]
    cases T <;> cases up <;> cases p <;>
      simp [div, arcs, Finset.sum_filter, src, dst, zGrid, endpointBalance, row, vec, K]
  peel₃ := by
    intro e
    cases T <;> cases up <;> cases e <;> decide
  second := by
    intro e
    rw [grid_m]
    cases T <;> cases up <;> cases e <;> decide
  second_balance := by
    intro p
    unfold lowerSupply
    rw [grid_q]
    cases T <;> cases up <;> cases p <;>
      simp [div, arcs, Finset.sum_filter, src, dst, gGrid, row, vec, K]
  peel₁₂ := by
    intro e
    cases T <;> cases up <;> cases e <;> decide

/-- Both the unqualified sum claim and the derived width estimate fail
on a decomposed graph flow admitting actual leaves. -/
theorem old_width_false :
    Nonempty (GraphLeaf (X width)) ∧
    (K width).rho2 - (K width).rho1 <
      (X width).upperWindow a + (X width).lowerWindow a ∧
    ((K width).d3 - (X width).upperWindow a) -
      ((X width).lowerWindow a - (K width).d3) <
        2 * (K width).d3 - ((K width).rho2 - (K width).rho1) := by
  refine ⟨⟨leaf width false⟩, ?_⟩
  norm_num [K3FractionalFlow.upperWindow, K3FractionalFlow.lowerWindow, normalized,
    K, X, x, row, vec, demands, rho1, rho2, e1, q, e2, m, d1, d2, d3, max_def]

/-- Two actual leaves attain the adjacent first-grid options. The one
farther from x′ is the uniquely safe direction at level one. -/
theorem nearest_false :
    (leaf nearest false).α a = -4/5 ∧
    (leaf nearest true).α a = 1/5 ∧
    |(leaf nearest true).α a| < |(leaf nearest false).α a| ∧
    ((leaf nearest false).data a).LevelOneSafe ((leaf nearest false).α a) ∧
    ¬ ((leaf nearest true).data a).LevelOneSafe ((leaf nearest true).α a) := by
  have down : (leaf nearest false).α a = -4/5 := by
    unfold GraphLeaf.α
    rw [xp]
    norm_num [leaf, zGrid, K, demands, vec, row, d3]
  have up : (leaf nearest true).α a = 1/5 := by
    unfold GraphLeaf.α
    rw [xp]
    norm_num [leaf, zGrid, K, demands, vec, row, d3]
  refine ⟨down, up, ?_, ?_, ?_⟩
  · rw [down, up]
    norm_num
  · rw [down]
    change (X nearest).lowerWindow a - (K nearest).d3 ≤ -4/5 ∧
      (-4/5 : ℝ) ≤ (K nearest).d3 - (X nearest).upperWindow a
    norm_num [K3FractionalFlow.upperWindow, K3FractionalFlow.lowerWindow, normalized,
      K, X, x, row, vec, demands, rho1, rho2, e1, q, e2, m, d1, d2, d3, max_def]
  · rw [up]
    intro h
    have hi : (1/5 : ℝ) ≤ (K nearest).d3 - (X nearest).upperWindow a := h.2
    norm_num [K3FractionalFlow.upperWindow, normalized, K, X, x, row, vec, demands,
      rho1, rho2, e1, q, e2, m, d1, d2, d3, max_def] at hi

private lemma gap_sigma (L : GraphLeaf (X gap)) :
    L.σ a = (L.g a : ℝ) * 3 - 6/5 := by
  have h := (L.route 2).div_flow src (dst gap) t₁
  simp [div, arcs, Finset.sum_filter, src, dst, endpointBalance, K, vec] at h
  change -(L.route 2).flow b + -(L.route 2).flow a = 0 at h
  have hp : (L.route 2).flow a = 0 := by
    have ha := (L.route 2).flow_nonneg a
    have hb := (L.route 2).flow_nonneg b
    omega
  unfold GraphLeaf.σ
  rw [hp, xp]
  norm_num [row, e2, m, d2, d3, K, demands, vec]

/-- A full e₂ gap is possible even with z and the peel fixed. No leaf
of the graph, including either stage-one choice, fills this gap. -/
theorem gap_false :
    (leaf gap false).z = (leaf gap true).z ∧
    (leaf gap false).route 2 = (leaf gap true).route 2 ∧
    (leaf gap false).σ a = -6/5 ∧ (leaf gap true).σ a = 9/5 ∧
    (K gap).e2 - (K gap).d3 < (leaf gap true).σ a - (leaf gap false).σ a ∧
    ∀ L : GraphLeaf (X gap), L.σ a ≤ -6/5 ∨ 9/5 ≤ L.σ a := by
  have down : (leaf gap false).σ a = -6/5 := by
    rw [gap_sigma]
    norm_num [leaf, gGrid, row]
  have up : (leaf gap true).σ a = 9/5 := by
    rw [gap_sigma]
    norm_num [leaf, gGrid, row]
  refine ⟨rfl, ?_, down, up, ?_, ?_⟩
  · apply DirectedPath.ext
    rfl
  · rw [down, up]
    norm_num [e2, m, d2, d3, K, demands, vec]
  · intro L
    rw [gap_sigma]
    by_cases h : L.g a ≤ 0
    · left
      have hi : (L.g a : ℝ) ≤ 0 := by exact_mod_cast h
      linarith
    · right
      have hi : (1 : ℝ) ≤ (L.g a : ℝ) := by exact_mod_cast (show 1 ≤ L.g a by omega)
      linarith

/-- Fixing the third peel through a removes the safe lower adjacent
option. All leaves with that peel fail the unconditioned second window.
A different peel realizes the missing option. -/
theorem fixed_peel_false :
    ((leaf boundary true).route 2).flow a = 1 ∧
    (leaf boundary false).σ a = -1/10 ∧
    ((leaf boundary false).data a).LevelTwoSafe ((leaf boundary false).σ a) ∧
    (∀ L : GraphLeaf (X boundary), (L.route 2).flow a = 1 →
      L.g a = 0 ∧ L.σ a = 9/10 ∧ ¬ (L.data a).LevelTwoSafe (L.σ a)) ∧
    FinalGood src (dst boundary) (X boundary) (leaf boundary true).route := by
  have down : (leaf boundary false).σ a = -1/10 := by
    unfold GraphLeaf.σ
    rw [xp]
    have hp : ((leaf boundary false).route 2).flow a = 0 := by decide
    rw [hp]
    norm_num [leaf, gGrid, row]
  refine ⟨by decide, down, ?_, ?_, ?_⟩
  · rw [down]
    change (X boundary).lowerWindow a - (K boundary).e2 ≤ -1/10 ∧
      (-1/10 : ℝ) ≤ (K boundary).e2 - (X boundary).upperWindow a
    norm_num [K3FractionalFlow.upperWindow, K3FractionalFlow.lowerWindow, normalized,
      K, X, x, row, vec, demands, rho1, rho2, e1, q, e2, m, d1, d2, d3, max_def]
  · intro L hp
    have h := L.second_balance t₃
    unfold lowerSupply at h
    rw [grid_q] at h
    simp [div, arcs, Finset.sum_filter, src, dst, K, vec] at h
    have hg : L.g a = 0 := by
      have ha := L.g_nonneg a
      have hd := L.g_nonneg d
      omega
    have hs : L.σ a = 9/10 := by
      unfold GraphLeaf.σ
      rw [hp, hg, xp]
      norm_num [d3, K, demands, vec, row]
    refine ⟨hg, hs, ?_⟩
    rw [hs]
    intro hsafe
    have hi : (9/10 : ℝ) ≤ (K boundary).e2 - (X boundary).upperWindow a := hsafe.2
    norm_num [K3FractionalFlow.upperWindow, normalized, K, X, x, row, vec, demands,
      rho1, rho2, e1, q, e2, m, d1, d2, d3, max_def] at hi
  · intro e
    cases e <;>
      simp [leaf, routingLoad, aggregate, paths, DirectedPath.flow, arcListFlow,
        pick, K, X, x, vec, row, d1, demands, Fin.sum_univ_succ] <;> norm_num

end
end Msverify.EstablishedBounds.TheoremF.Controls

namespace Msverify.EstablishedBounds.TheoremF.Separation

open Controls (vec)
open K3Instance K3FractionalFlow
noncomputable section

inductive Vertex where
  | s | w | t₁ | t₂ | t₃
  deriving DecidableEq, Fintype

inductive Arc where
  | a | b | u | v | z
  deriving DecidableEq, Fintype

open Vertex Arc

def src : Arc → Vertex
  | a | b | z => s
  | u | v => w

def dst : Arc → Vertex
  | a | b => w
  | u => t₁
  | v => t₂
  | z => t₃

private theorem arcs : (Finset.univ : Finset Arc) = {a,b,u,v,z} := by
  ext e
  cases e <;> simp

def five {α : Type} (A B U V Z : α) : Arc → α
  | a => A
  | b => B
  | u => U
  | v => V
  | z => Z

def K : K3Instance src dst where
  source := s
  terminal := vec t₁ t₂ t₃
  demand := vec 3 3 2
  dag := by
    refine ⟨fun p => if p = s then 0 else if p = w then 1 else 2, ?_⟩
    intro e
    cases e <;> decide
  terminal_ne_source := by intro i; fin_cases i <;> decide
  demand_pos := by intro i; fin_cases i <;> norm_num [vec]
  demand_order₁₂ := by norm_num [vec]
  demand_order₂₃ := by norm_num [vec]

def x : Commodity3 → Arc → ℝ :=
  vec (five (27/10) (3/10) 3 0 0) (five (27/10) (3/10) 0 3 0) (five 0 0 0 0 2)

def X : K3FractionalFlow src dst K where
  commodity := x
  nonneg := by intro i e; fin_cases i <;> cases e <;> norm_num [x, five, vec]
  divergence := by
    intro i p
    fin_cases i <;> cases p <;>
      simp [div, arcs, Finset.sum_filter, realEndpointBalance, src, dst, x, five, vec, K] <;>
      norm_num

def choices (swap : Bool) : Commodity3 → List Arc :=
  vec [if swap then b else a,u] [if swap then a else b,v] [z]

def paths (swap : Bool) : Routing src dst K.source K.terminal :=
  fun i =>
    { arcs := choices swap i
      arcs_ne_nil := by cases swap <;> fin_cases i <;> decide
      arc_nodup := by cases swap <;> fin_cases i <;> decide
      start_eq := by cases swap <;> fin_cases i <;> rfl
      end_eq := by cases swap <;> fin_cases i <;> rfl
      chain := by cases swap <;> fin_cases i <;> simp [choices, vec, src, dst]
      vertex_nodup := by cases swap <;> fin_cases i <;> decide }

def leaf (swap : Bool) : GraphLeaf X where
  route := paths swap
  z := five 1 1 1 1 1
  g := five 1 1 1 1 0
  first := by
    intro e
    cases e <;> norm_num [X, x, five, K, vec, roundedAggregate, normalized,
      e1, q, e2, m, d1, d2, d3, abs_of_neg]
  first_balance := by
    intro p
    cases p <;>
      simp [div, arcs, Finset.sum_filter, src, dst, five, lowerSupply, endpointBalance,
        K, vec, q, e2, m, d1, d2, d3] <;> norm_num
  peel₃ := by intro e; cases swap <;> cases e <;> decide
  second := by
    intro e
    rw [show K.m = 1 from by norm_num [m, d2, d3, K, vec]]
    cases swap <;> cases e <;> decide
  second_balance := by
    intro p
    cases p <;>
      simp [div, arcs, Finset.sum_filter, src, dst, five, lowerSupply,
        K, vec, q, e2, m, d1, d2, d3] <;> norm_num
  peel₁₂ := by intro e; cases swap <;> cases e <;> decide

/-- Satisfying both weak bounds at a leaf need not imply the B11
mixed inequalities there. Swapping two equal labels repairs them. -/
theorem good_without_coupled :
    FinalGood src dst X (leaf false).route ∧ ¬ (leaf false).Coupled ∧
    (leaf true).Coupled ∧ FinalGood src dst X (leaf true).route := by
  have h : (leaf true).Coupled := by
    intro e
    cases e <;>
      simp [GraphLeaf.σ, leaf, paths, choices, DirectedPath.flow, arcListFlow,
        K3FractionalFlow.upperWindow, K3FractionalFlow.lowerWindow,
        roundedAggregate, normalized, X, x, K, five, vec, rho1, rho2, e1, q, e2, m, d1, d2,
        d3] <;> norm_num [max_def]
  refine ⟨?_, ?_, h, (leaf true).finalGood_of_coupled h⟩
  · intro e
    cases e <;> simp [leaf, paths, choices, DirectedPath.flow, arcListFlow,
      routingLoad, aggregate, X, x, K, five, vec, d1, Fin.sum_univ_succ] <;> norm_num
  · intro hc
    have hbad := (hc a).2 (by decide)
    have hσ : (leaf false).σ a = -8/5 := by
      unfold GraphLeaf.σ
      rw [show ((leaf false).route 2).flow a = 0 by decide]
      norm_num [leaf, X, x, K, five, vec, roundedAggregate, normalized, e1, q, e2, m, d1, d2, d3]
    rw [hσ] at hbad
    norm_num [K3FractionalFlow.lowerWindow, normalized, X, x, K, five, vec,
      rho1, rho2, e1, q, e2, m, d1, d2, d3, max_def] at hbad

end
end Msverify.EstablishedBounds.TheoremF.Separation

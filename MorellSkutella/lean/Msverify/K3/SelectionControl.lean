/-
A Q2-09 witness can fail the triple threshold even with the Q1 cap
system feasible. See SelectionControl.md for the exact scope.
-/
import Msverify.Foundations.K3Decomposition
import Msverify.K3.Q1.S2XCorrespondence
import Msverify.K3.Q2.Foundation
import Msverify.K3.Core.DamageAndLowerSide

namespace Msverify.K3.SelectionControl

open Q1 Q2.Foundation
noncomputable section

inductive Vertex where
  | s | w | t₁ | t₂ | t₃
  deriving Fintype, DecidableEq

inductive Arc where
  | a | b | c | u | v | z
  deriving Fintype, DecidableEq

open Vertex Arc

def fromV : Arc → Vertex
  | a | b | c => s
  | u | v | z => w

def toV : Arc → Vertex
  | a | b | c => w
  | u => t₁
  | v => t₂
  | z => t₃

def col {α : Type} (r s t : α) (i : Commodity3) :=
  if i.val = 0 then r else if i.val = 1 then s else t

def K : K3Instance fromV toV where
  source := s
  terminal := col t₁ t₂ t₃
  demand := col 3 3 2
  dag := by
    refine ⟨fun p => if p = s then 0 else if p = w then 1 else 2, ?_⟩
    intro e
    cases e <;> decide
  terminal_ne_source := by intro i; fin_cases i <;> decide
  demand_pos := by intro i; fin_cases i <;> norm_num [col]
  demand_order₁₂ := by norm_num [col]
  demand_order₂₃ := by norm_num [col]

private lemma arcs : (Finset.univ : Finset Arc) = {a, b, c, u, v, z} := by
  ext e
  cases e <;> simp

/-- Values in the fixed order a,b,c,u,v,z. -/
def row {α : Type} (A B C U V Z : α) : Arc → α
  | a => A
  | b => B
  | c => C
  | u => U
  | v => V
  | z => Z

def x : Commodity3 → Arc → ℝ :=
  col (row (3/2) (3/4) (3/4) 3 0 0)
    (row (3/2) (3/4) (3/4) 0 3 0) (row 1 (1/2) (1/2) 0 0 2)

def X : K3FractionalFlow fromV toV K where
  commodity := x
  nonneg := by
    intro i e
    fin_cases i <;> cases e <;> norm_num [x, row, col]
  divergence := by
    intro i p
    fin_cases i <;> cases p <;>
      simp [div, arcs, Finset.sum_filter, fromV, toV, x, row, K, col, realEndpointBalance] <;> norm_num

theorem regime : K.OpenRegime ∧ MQOne K := by
  norm_num [K3Instance.OpenRegime, MQOne, K3Instance.rho2, K3Instance.q, K3Instance.e2,
    K3Instance.m, K3Instance.d1, K3Instance.d2, K3Instance.d3, K, col]

theorem pathDecomposition (i : Commodity3) :
    PathDecomposition fromV toV K.source (K.terminal i) (K.demand i) (X.commodity i) :=
  X.pathDecomposition fromV toV i

theorem loads (e : Arc) : X.aggregate e = row 4 2 2 3 3 2 e := by
  cases e <;> norm_num [K3FractionalFlow.aggregate, Fin.sum_univ_succ, X, x, row, col]

theorem lowers (e : Arc) : X.undiscountedLower e = row 1 0 0 0 0 0 e := by
  cases e <;>
    norm_num [K3FractionalFlow.undiscountedLower, K3FractionalFlow.roundedAggregate,
      K3FractionalFlow.lowerWindow, K3FractionalFlow.normalized, K3Instance.c,
      K3Instance.e1, K3Instance.rho1, K3Instance.rho2, K3Instance.q, K3Instance.e2,
      K3Instance.m, K3Instance.d1, K3Instance.d2, K3Instance.d3, K, X, x, row, col, max_def]

def Q : DirectedPath fromV toV K.source (K.terminal 0) where
  arcs := [a, u]
  arcs_ne_nil := by decide
  arc_nodup := by decide
  start_eq := rfl
  end_eq := rfl
  chain := by simp [fromV, toV]
  vertex_nodup := by decide

def R : DirectedPath fromV toV K.source (K.terminal 1) where
  arcs := [a, v]
  arcs_ne_nil := by decide
  arc_nodup := by decide
  start_eq := rfl
  end_eq := rfl
  chain := by simp [fromV, toV]
  vertex_nodup := by decide

def P : DirectedPath fromV toV K.source (K.terminal 2) where
  arcs := [a, z]
  arcs_ne_nil := by decide
  arc_nodup := by decide
  start_eq := rfl
  end_eq := rfl
  chain := by simp [fromV, toV]
  vertex_nodup := by decide

def R₂ : DirectedPath fromV toV K.source (K.terminal 1) where
  arcs := [b, v]
  arcs_ne_nil := by decide
  arc_nodup := by decide
  start_eq := rfl
  end_eq := rfl
  chain := by simp [fromV, toV]
  vertex_nodup := by decide

def bad : Arc → ℤ := row 3 0 0 1 1 1
def good : Arc → ℤ := row 2 1 0 1 1 1

theorem bad_decomposition (e : Arc) : Q.flow e + R.flow e + P.flow e = bad e := by
  cases e <;> simp [bad, row, Q, R, P, DirectedPath.flow, arcListFlow]

theorem good_decomposition (e : Arc) : Q.flow e + R₂.flow e + P.flow e = good e := by
  cases e <;> simp [good, row, Q, R₂, P, DirectedPath.flow, arcListFlow]

private theorem mid (e : Arc) : X.Mid e ↔ e = b ∨ e = c ∨ e = z := by
  cases e <;> norm_num [K3FractionalFlow.Mid, loads, row, K3Instance.d3, K3Instance.d2, K, col] <;> decide

private theorem no_thin (e : Arc) : ¬ X.Thin e := by
  cases e <;> norm_num [K3FractionalFlow.Thin, loads, row, K3Instance.d3, K, col]

private theorem profile (e : Arc) : s2xUpper X e = some 2 := by
  unfold s2xUpper
  rw [if_neg (no_thin e)]
  cases e <;> norm_num [loads, row, K3Instance.c, K3Instance.rho2, K3Instance.e2,
    K3Instance.m, K3Instance.d2, K3Instance.d3, K, col]

theorem bad_q2 : CarrierPathFeasible X P bad where
  nonneg := by intro e; cases e <;> decide
  lower := by intro e; rw [lowers]; cases e <;> decide
  path_le := by intro e; cases e <;> decide
  thin_cap := fun e h => (no_thin e h).elim
  mid_path_cap := by
    intro e h
    rcases (mid e).mp h with rfl | rfl | rfl <;> decide
  divergence := by
    intro p
    have hq : K.q = 1 := regime.2.2
    unfold absorbedSupply
    rw [hq]
    cases p <;> simp [div, arcs, Finset.sum_filter, fromV, toV, bad, row, K, col]

theorem good_q2 : CarrierPathFeasible X P good where
  nonneg := by intro e; cases e <;> decide
  lower := by intro e; rw [lowers]; cases e <;> decide
  path_le := by intro e; cases e <;> decide
  thin_cap := fun e h => (no_thin e h).elim
  mid_path_cap := by
    intro e h
    rcases (mid e).mp h with rfl | rfl | rfl <;> decide
  divergence := by
    intro p
    have hq : K.q = 1 := regime.2.2
    unfold absorbedSupply
    rw [hq]
    cases p <;> simp [div, arcs, Finset.sum_filter, fromV, toV, good, row, K, col]

def good_s2x : S2XCappedCarrier X where
  carrier := good
  bounds := by
    intro e
    refine ⟨good_q2.lower e, ?_⟩
    rw [profile]
    intro n hn
    obtain rfl := Option.some.inj hn
    cases e <;> decide
  divergence := good_q2.divergence

theorem bad_not_s2x : ¬ ∃ W : S2XCappedCarrier X, W.carrier = bad := by
  rintro ⟨W, hw⟩
  have h := (W.bounds a).2 2 (profile a)
  rw [hw] at h
  exact (by decide : ¬ bad a ≤ 2) h

/-- Even changing all three labels cannot repair this particular carrier. -/
theorem bad_every_labeling
    (p : DirectedPath fromV toV K.source (K.terminal 0))
    (r : DirectedPath fromV toV K.source (K.terminal 1))
    (t : DirectedPath fromV toV K.source (K.terminal 2))
    (h : ∀ e, p.flow e + r.flow e + t.flow e = bad e) :
    ¬ DamageThresholds X p r t ∧ ¬ UpperSafe X p r t := by
  have hs : p.flow a + r.flow a + t.flow a = 3 := h a
  have hp := p.flow_le_one a
  have hr := r.flow_le_one a
  have ht := t.flow_le_one a
  have fail : ¬ DamageThresholds X p r t := by
    intro hh
    have impossible := (hh a).2.2.2 (by omega) (by omega) (by omega)
    norm_num [loads, row, K3Instance.d2, K3Instance.d3, K, col] at impossible
  exact ⟨fail, fun ok => fail ((damageThresholds_iff_upperSafe X p r t).mpr ok)⟩

/-- This Q2 witness fails both the triple threshold and the upper error bound. -/
theorem bad_witness : CarrierPathFeasible X P bad ∧
    ¬ DamageThresholds X Q R P ∧ ¬ UpperSafe X Q R P :=
  ⟨bad_q2, bad_every_labeling Q R P bad_decomposition⟩

/-- A different Q2 carrier satisfies S2X, has no doubled mids and works
for both sides of the desired error bound. -/
theorem good_witness : CarrierPathFeasible X P good ∧
    (∃ W : S2XCappedCarrier X, W.carrier = good) ∧
    (∀ e, X.Mid e → good e ≤ 1) ∧
    DamageThresholds X Q R₂ P ∧ UpperSafe X Q R₂ P ∧ LowerSafe X Q R₂ P := by
  have hi : UpperSafe X Q R₂ P := by
    intro e
    rw [loads]
    cases e <;> simp [threePathLoad, Q, R₂, P, DirectedPath.flow,
      arcListFlow, row, K3Instance.d1, K3Instance.d2, K3Instance.d3, K, col] <;> norm_num
  refine ⟨good_q2, ⟨good_s2x, rfl⟩, ?_,
    (damageThresholds_iff_upperSafe X Q R₂ P).mpr hi, hi, ?_⟩
  · intro e h
    rcases (mid e).mp h with rfl | rfl | rfl <;> decide
  · intro e
    rw [loads]
    cases e <;> simp [threePathLoad, Q, R₂, P, DirectedPath.flow,
      arcListFlow, row, K3Instance.d1, K3Instance.d2, K3Instance.d3, K, col] <;> norm_num

end
end Msverify.K3.SelectionControl

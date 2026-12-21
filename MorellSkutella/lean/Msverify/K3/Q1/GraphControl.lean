/-
A nonvacuous PC1 designation. The tied first two commodities share a
terminal with an outgoing unused arc. Changing the head of that arc
changes reachability without changing the feasible mass vector.
-/
import Msverify.K3.Q1.LemmaOM

namespace Msverify.K3.Q1.GraphControl

noncomputable section

inductive Vertex
  | s | t | u | z
  deriving Fintype, DecidableEq

inductive Arc
  | a | b | c | d | e
  deriving Fintype, DecidableEq

open Vertex Arc

def tail : Arc → Vertex
  | e => t
  | _ => s

def head (link : Bool) : Arc → Vertex
  | e => if link then z else u
  | d => z
  | _ => t

def K (link : Bool) : K3Instance tail (head link) where
  source := s
  terminal := fun i => if i.val = 2 then z else t
  demand := fun i => if i.val = 2 then 2 else 3
  dag := by
    refine ⟨fun p => if p = s then 0 else if p = t then 1 else 2, ?_⟩
    intro f
    cases link <;> cases f <;> decide
  terminal_ne_source := by intro i; split <;> decide
  demand_pos := by intro i; split <;> norm_num
  demand_order₁₂ := by norm_num
  demand_order₂₃ := by norm_num

private lemma arcs : (Finset.univ : Finset Arc) = {a,b,c,d,e} := by
  ext f
  cases f <;> simp

def x (i : Commodity3) : Arc → ℝ
  | a | b | c => if i.val = 2 then 0 else 1
  | d => if i.val = 2 then 2 else 0
  | e => 0

def X (link : Bool) : K3FractionalFlow tail (head link) (K link) where
  commodity := x
  nonneg := by
    intro i f
    fin_cases i <;> cases f <;> norm_num [x]
  divergence := by
    intro i p
    fin_cases i <;> cases p <;>
      simp [div, arcs, Finset.sum_filter, head, tail, x, K, realEndpointBalance] <;> norm_num

theorem regime (link : Bool) :
    (K link).m = 1 ∧ (K link).q = 1 ∧ (K link).OpenRegime := by
  norm_num [K3Instance.OpenRegime, K3Instance.rho2, K3Instance.m,
    K3Instance.q, K3Instance.e2, K3Instance.d1, K3Instance.d2, K3Instance.d3, K]

theorem loads (link : Bool) (f : Arc) :
    (X link).aggregate f = if f = e then 0 else 2 := by
  cases f <;> simp [K3FractionalFlow.aggregate, Fin.sum_univ_succ, X, x] <;> norm_num

theorem lowers (link : Bool) (f : Arc) :
    (X link).undiscountedLower f = 0 := by
  by_contra hn
  have h := ((k3_window_certificate (X link)
    ((X link).pathDecomposition tail (head link))).lower_support f hn).2.2.1
  have hpos := (X link).undiscountedLower_nonneg f
  have hone : (1 : ℝ) ≤ (X link).undiscountedLower f := by
    exact_mod_cast (show 1 ≤ (X link).undiscountedLower f by omega)
  have hc : (K link).c = 2 := by
    norm_num [K3Instance.c, K3Instance.e2, K3Instance.m, K3Instance.d2, K3Instance.d3, K]
  rw [hc, loads] at h
  split at h <;> linarith

theorem eligible (link : Bool) :
    (X link).Mid a ∧ (X link).commodity 2 a = 0 := by
  constructor
  · unfold K3FractionalFlow.Mid
    rw [loads]
    norm_num [K3Instance.d2, K3Instance.d3, K, show a ≠ e by decide]
  · rfl

theorem reachability (link : Bool) :
    head link a ∈ unreachableRegion (tail := tail) (head := head link)
      ((K link).terminal 2) ↔ link = false := by
  classical
  rw [unreachableRegion, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  cases link
  · have hclosed : SuccessorClosed tail (head false) {t,u} := by
      ext f
      cases f <;> simp [outCut, head, tail]
    exact iff_of_true (not_reachable_of_successorClosed tail (head false) hclosed
      (by simp [head]) (by simp [K])) rfl
  · exact iff_of_false (fun h => h (Relation.ReflTransGen.single ⟨e, rfl, rfl⟩)) (by decide)

def concentrated : Arc → ℤ
  | a => 2
  | d => 1
  | _ => 0

def s2x (link : Bool) : S2XCappedCarrier (X link) where
  carrier := concentrated
  bounds := by
    intro f
    rw [lowers]
    have hc : (K link).c = 2 := by
      norm_num [K3Instance.c, K3Instance.e2, K3Instance.m, K3Instance.d2, K3Instance.d3, K]
    have hr : (K link).rho2 = 1 := by
      norm_num [K3Instance.rho2, K3Instance.e2, K3Instance.m, K3Instance.d3, K3Instance.d2, K]
    have hd : (K link).d3 = 2 := rfl
    cases f <;>
      simp [concentrated, s2xUpper, K3FractionalFlow.Thin, loads, hc, hr, hd]
  divergence := by
    intro v
    unfold absorbedSupply
    rw [(regime link).2.1]
    cases v <;> simp [div, arcs, Finset.sum_filter, head, tail,
      concentrated, K]

/-- The S2X witness uses the full two units available on the designated
arc. PC1 is nonempty and requires a different choice in both graphs. -/
theorem distinct_choices (link : Bool) :
    (s2x link).carrier a = 2 ∧ Nonempty (PC1CappedCarrier (X link) a) ∧
    ∀ n : PC1CappedCarrier (X link) a, n.carrier ≠ (s2x link).carrier := by
  have ⟨hm, hq, ho⟩ := regime link
  have ⟨hmid, hz⟩ := eligible link
  refine ⟨rfl, pc1_of_zero (X link) hm hq ho a hmid hz, ?_⟩
  intro n heq
  have h := (n.bounds a).2 1 (by simp [pc1Upper])
  rw [heq] at h
  exact (by decide : ¬ (2 : ℤ) ≤ 1) h

end
end Msverify.K3.Q1.GraphControl

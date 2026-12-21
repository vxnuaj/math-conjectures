/- A precise H05 variant. A strict decrease of (maximum absolute error,
number attaining the maximum) can fail even with unrestricted best response. -/
import Msverify.Foundations

namespace Msverify.K3.Historical.Minimax

abbrev Idx := Fin 4
inductive Vertex
  | s | lane (j : Idx) | dest (i : Idx)
  deriving DecidableEq, Fintype

inductive Arc
  | trunk (j : Idx) | branch (i : Idx) (b : Bool)
  deriving DecidableEq, Fintype

open Vertex Arc

def via (i : Idx) (b : Bool) : Idx :=
  if i < 2 then (if b then 1 else 0) else (if b then i else 1)

def tail : Arc → Vertex
  | trunk _ => s
  | branch i b => lane (via i b)

def head : Arc → Vertex
  | trunk j => lane j
  | branch i _ => dest i

def rank : Vertex → ℕ
  | s => 0
  | lane _ => 1
  | dest _ => 2

theorem dag : IsRankedDAG tail head :=
  ⟨rank, by decide⟩

def input : Arc → ℤ
  | trunk j => if j = 0 then 2 else if j = 1 then 6 else 4
  | branch i b => if i < 2 then (if b then 3 else 1) else (if b then 4 else 0)

theorem feasible :
    FractionalMultiflow tail head s dest (fun _ => 4) (fun a => input a) := by
  have h : ∀ v, div tail head input v = intMultiflowBalance s dest (fun _ => 4) v := by
    decide
  refine ⟨fun a => ?_,fun v => ?_⟩
  · change (0 : ℝ) ≤ (input a : ℝ)
    exact_mod_cast (show ∀ a, 0 ≤ input a by decide) a
  · rw [div_intCast, h]
    simp [intMultiflowBalance, multiflowBalance, endpointBalance, realEndpointBalance]
    norm_num

def path (i : Idx) (b : Bool) : DirectedPath tail head s (dest i) where
  arcs := [trunk (via i b), branch i b]
  arcs_ne_nil := by simp
  arc_nodup := by simp
  start_eq := rfl
  end_eq := rfl
  chain := by simp [tail,head]
  vertex_nodup := by simp [head]

theorem all_paths (i : Idx) (p : DirectedPath tail head s (dest i)) :
    ∃ b, p = path i b := by
  rcases p with ⟨l,hn,_,hs,he,hc,_⟩
  cases l with
  | nil => contradiction
  | cons a l =>
    cases a with
    | branch => cases hs
    | trunk j =>
      cases l with
      | nil => cases he
      | cons a l =>
        have h := hc.rel
        cases a with
        | trunk => cases h
        | branch k b =>
          change lane j = lane (via k b) at h
          cases l with
          | cons a l =>
            have h' := hc.tail.rel
            cases a <;> cases h'
          | nil =>
            change dest k = dest i at he
            cases he
            cases h
            exact ⟨b,rfl⟩

def initial : Routing tail head s dest := fun i => path i false

def score (p : Routing tail head s dest) (a : Arc) : ℤ :=
  |intRoutingLoad tail head (fun _ => 4) p a - input a|

/-- A single arc has error six, all other errors are strictly smaller. -/
def SinglePeak (p : Routing tail head s dest) : Prop :=
  ∃ a, score p a = 6 ∧ ∀ z, z ≠ a → score p z < 6

theorem stuck : SinglePeak initial ∧
    ∀ i (p : DirectedPath tail head s (dest i)),
      SinglePeak (Function.update initial i p) := by
  have h : ∀ (i : Idx) (b : Bool), SinglePeak (Function.update initial i (path i b)) := by
    unfold SinglePeak
    decide +kernel
  refine ⟨by unfold SinglePeak; decide, ?_⟩
  intro i p
  obtain ⟨b,rfl⟩ := all_paths i p
  exact h i b

theorem control :
    ∃ p : Routing tail head s dest, ∀ a, score p a ≤ 4 := by
  exact ⟨fun i => path i (decide (i = 0 ∨ i = 2)), by decide⟩

theorem score_real (p : Routing tail head s dest) (a : Arc) :
    (score p a : ℝ) = |routingLoad tail head (fun _ => 4) p a - input a| := by
  rw [score, Int.cast_abs, Int.cast_sub, cast_intRoutingLoad]
  norm_num

end Msverify.K3.Historical.Minimax

namespace Msverify.K3.Historical.Minimax.Preselection
open Vertex Arc

def input : Arc → ℤ
  | trunk j => if j = 0 then 12 else if j = 1 then 10 else 5
  | branch i b => if i < 2 then (if b then 2 else 6) else (if b then 5 else 3)

theorem feasible :
    FractionalMultiflow tail head s dest (fun _ => 8) (fun a => input a) := by
  have h : ∀ v, div tail head input v = intMultiflowBalance s dest (fun _ => 8) v := by
    decide
  refine ⟨fun a => ?_,fun v => ?_⟩
  · change (0 : ℝ) ≤ (input a : ℝ)
    exact_mod_cast (show ∀ a, 0 ≤ input a by decide) a
  · rw [div_intCast, h]
    simp [intMultiflowBalance, multiflowBalance, endpointBalance, realEndpointBalance]
    norm_num

def current : Routing tail head s dest := fun i => path i (decide (2 ≤ i))

def error (p : Routing tail head s dest) (a : Arc) : ℤ :=
  |intRoutingLoad tail head (fun _ => 8) p a - input a|

theorem error_real (p : Routing tail head s dest) (a : Arc) :
    (error p a : ℝ) = |routingLoad tail head (fun _ => 8) p a - input a| := by
  rw [error, Int.cast_abs, Int.cast_sub, cast_intRoutingLoad]
  norm_num

/-- Every different path has strictly worse on-path maximum, yet every
such move would bring all errors within the budget. -/
theorem missed :
    error current (trunk 1) = 10 ∧
    ∀ i (p : DirectedPath tail head s (dest i)), p ≠ current i →
      (∃ a ∈ p.arcs, ∀ b ∈ (current i).arcs,
        error current b < error (Function.update current i p) a) ∧
      ∀ a, error (Function.update current i p) a ≤ 6 := by
  have h : ∀ i b, b ≠ decide (2 ≤ i) →
      (∃ a ∈ (path i b).arcs, ∀ z ∈ (current i).arcs,
        error current z < error (Function.update current i (path i b)) a) ∧
      ∀ a, error (Function.update current i (path i b)) a ≤ 6 := by decide +kernel
  refine ⟨by decide,?_⟩
  intro i p hp
  obtain ⟨b,rfl⟩ := all_paths i p
  exact h i b (fun e => hp (by rw [e]; rfl))

end Msverify.K3.Historical.Minimax.Preselection

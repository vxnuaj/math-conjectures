import NetworkPaths
/-! The signed incidence matrix has one row per non-root vertex.
Taking all child-side cut sums inverts the tree block over ℤ. -/
noncomputable section
open Finset Matrix Real
open scoped Matrix
namespace Mass.Network
open Laminar Hierarchy
variable {v c : ℕ} {K : Type} [DecidableEq K] [Fintype K]

def atVertex (i : Fin v) (a : Fin (v+1)) : ℤ := if i.succ = a then 1 else 0

def edge (a b : Fin (v+1)) (i : Fin v) : ℤ := atVertex i a - atVertex i b

namespace Rooted
variable (P : Rooted v)

def crosses (i : Fin v) (a : Fin (v+1)) : ℤ := if i ∈ P.path a then 1 else 0

def cuts : Mat v v := Matrix.of fun i j => P.crosses i j.succ

def incidence : Mat v v := Matrix.of fun i j => edge j.succ (P.parent j) i

theorem atCut (i : Fin v) (a : Fin (v+1)) :
    (∑ j, P.cuts i j * atVertex j a) = P.crosses i a := by
  cases a using Fin.cases with
  | zero => simp [atVertex,crosses,pathRoot]
  | succ k => simp [atVertex,cuts]

theorem edgeCut (i : Fin v) (a b : Fin (v+1)) :
    (∑ j, P.cuts i j * edge a b j) = P.crosses i a - P.crosses i b := by
  simp only [edge,mul_sub,sum_sub_distrib,atCut]

theorem step (i j : Fin v) :
    P.crosses i j.succ - P.crosses i (P.parent j) = if i = j then 1 else 0 := by
  by_cases e : i = j
  · subst i; simp [crosses,pathSucc,notParent]
  simp [crosses,pathSucc,e]

theorem inverse : P.cuts * P.incidence = 1 := by
  ext i j
  rw [mul_apply,Matrix.one_apply]
  exact (P.edgeCut _ _ _).trans (P.step i j)

theorem detects {b : Vec v} (h : P.cuts *ᵥ b = 0) : b = 0 := by
  have e := congrArg P.incidence.mulVec h
  rwa [mulVec_mulVec,_root_.mul_eq_one_comm.mp P.inverse,one_mulVec,mulVec_zero] at e

end Rooted

structure Graph (v c : ℕ) (K : Type) where
  tree : Rooted v
  tail : Fin c → Fin (v+1)
  label : Fin c → K
  dest : K → Fin (v+1)

namespace Graph
variable (G : Graph v c K)

def matrix : Mat v (v+c) := Matrix.of fun i => Fin.addCases
  (fun j => G.tree.incidence i j)
  (fun a => edge (G.tail a) (G.dest (G.label a)) i)

def chord (x : Vec (v+c)) (a : Fin c) := x (Fin.natAdd v a)

omit [DecidableEq K] [Fintype K] in
theorem cutEquation (x : Vec (v+c)) (i : Fin v) :
    (G.tree.cuts *ᵥ G.matrix *ᵥ x) i = x (Fin.castAdd c i) +
      ∑ a, (G.tree.crosses i (G.tail a) - G.tree.crosses i (G.dest (G.label a))) * chord x a := by
  rw [mulVec_mulVec,mulVec,dotProduct,Fin.sum_univ_add]
  have e (j : Fin v) : (G.tree.cuts * G.matrix) i (Fin.castAdd c j) = if i = j then 1 else 0 := by
    simpa [mul_apply,matrix,Matrix.one_apply] using congrArg (fun M : Mat v v => M i j) G.tree.inverse
  have f (j : Fin c) : (G.tree.cuts * G.matrix) i (Fin.natAdd v j) =
      G.tree.crosses i (G.tail j) - G.tree.crosses i (G.dest (G.label j)) := by
    simp only [mul_apply,matrix,of_apply,Fin.addCases_right,Rooted.edgeCut]
  simp [e,f,chord]

end Graph
end Mass.Network

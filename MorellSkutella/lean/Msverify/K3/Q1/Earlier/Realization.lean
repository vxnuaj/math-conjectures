/-
Q1-13b as an actual entering arc of a finite S2X cut.
The simultaneous S2X carrier is exhibited separately.
-/
import Msverify.K3.Q1.Earlier.Telescope
import Msverify.K3.Q1.S2XCorrespondence

namespace Msverify.K3.Q1.Earlier
noncomputable section
namespace Gadget

inductive Vertex
  | src | ext | split | t1 | t2 | t3
  deriving Fintype, DecidableEq

inductive Edge
  | left | right | shared | one | two | short1 | short2 | last
  deriving Fintype, DecidableEq

open Vertex Edge

def tail : Edge → Vertex
  | shared => ext
  | one | two => split
  | _ => src

def head : Edge → Vertex
  | left | right => ext
  | shared => split
  | one | short1 => t1
  | two | short2 => t2
  | last => t3

def dest (i : Commodity3) := if i.val = 0 then t1 else if i.val = 1 then t2 else t3

def K : K3Instance tail head where
  source := src
  terminal := dest
  demand := fun i => if i.val = 2 then 1 else 7/5
  dag := by
    refine ⟨fun p => if p = src then 0 else if p = ext then 1 else if p = split then 2 else 3,?_⟩
    intro e
    cases e <;> decide
  terminal_ne_source := by intro i; fin_cases i <;> decide
  demand_pos := by intro i; split <;> norm_num
  demand_order₁₂ := by norm_num
  demand_order₂₃ := by norm_num

def amount (i : Commodity3) : Edge → ℝ
  | left | one => if i.val = 0 then 63/50 else 0
  | right | two => if i.val = 1 then 63/50 else 0
  | shared => if i.val = 2 then 0 else 63/50
  | short1 => if i.val = 0 then 7/50 else 0
  | short2 => if i.val = 1 then 7/50 else 0
  | last => if i.val = 2 then 1 else 0

theorem edges : (Finset.univ : Finset Edge) = {left,right,shared,one,two,short1,short2,last} := by
  ext e
  cases e <;> simp

def X : K3FractionalFlow tail head K where
  commodity := amount
  nonneg := by intro i e; fin_cases i <;> cases e <;> norm_num [amount]
  divergence := by
    intro i v
    fin_cases i <;> cases v <;>
      simp [div,edges,Finset.sum_filter,tail,head,amount,realEndpointBalance,K,dest] <;> norm_num

def S : Finset Vertex := {src,split,t1,t2,t3}

theorem params : K.m = 1 ∧ K.q = 1 ∧ K.OpenRegime ∧ K.c = 1 ∧
    K.rho1 = 2/5 ∧ K.rho2 = 2/5 ∧ K.e1 = 1 ∧ K.e2 = 1 := by
  norm_num [K3Instance.OpenRegime,K3Instance.rho1,K3Instance.rho2,K3Instance.q,
    K3Instance.e1,K3Instance.c,K3Instance.e2,K3Instance.m,K3Instance.d1,
    K3Instance.d2,K3Instance.d3,K]

def load : Edge → ℝ
  | shared => 63/25
  | short1 | short2 => 7/50
  | last => 1
  | _ => 63/50

theorem loads (e : Edge) : X.aggregate e = load e := by
  simp only [K3FractionalFlow.aggregate,Fin.sum_univ_succ]
  cases e <;> norm_num [X,amount,load]

def n : Edge → ℤ
  | shared => 2
  | short1 | short2 => 0
  | _ => 1

theorem counts (e : Edge) : X.undiscountedLower e = if e = shared then 2 else 0 := by
  obtain ⟨_,_,_,hc,ha,hb,h1,h2⟩ := params
  rw [K3FractionalFlow.undiscountedLower,K3FractionalFlow.roundedAggregate,
    K3FractionalFlow.lowerWindow,hc,ha,hb,h1,h2]
  cases e <;> simp [K3FractionalFlow.normalized,X,K,amount] <;> norm_num

theorem upper (e : Edge) :
    s2xUpper X e = (if e = shared then none else if e = short1 ∨ e = short2 then some 1
      else some 2) := by
  obtain ⟨_,_,_,hc,_,hb,_,_⟩ := params
  have hd : K.d3 = 1 := rfl
  rw [s2xUpper,K3FractionalFlow.Thin,loads,hc,hb,hd]
  cases e <;> simp [load] <;> norm_num

def carrier : S2XCappedCarrier X where
  carrier := n
  bounds := by
    intro e
    rw [counts,upper]
    cases e <;> simp [n]
  divergence := by
    intro v
    rw [absorbedSupply,params.2.1]
    cases v <;> simp [div,edges,Finset.sum_filter,tail,head,n,K,dest]

theorem crossing :
    K.source ∈ S ∧ (∀ i, K.terminal i ∈ S) ∧
    inCut tail head S = {shared} ∧ outCut tail head S = {left,right} ∧
    s2xUpper X left = some 2 ∧ s2xUpper X right = some 2 ∧
    X.normalized 0 shared = 9/10 ∧ X.normalized 1 shared = 9/10 ∧
    X.commodity 2 shared = 0 ∧ X.undiscountedLower shared = 2 ∧
    X.aggregate shared < Arc.proposed K.c K.rho2 (X.commodity 2 shared)
      (X.undiscountedLower shared) ∧ carrier.carrier shared = 2 := by
  refine ⟨by decide,by decide,by decide,by decide,?_,?_,?_,?_,rfl,?_,?_,rfl⟩
  · simp [upper]
  · simp [upper]
  · norm_num [K3FractionalFlow.normalized,X,K,amount]
  · norm_num [K3FractionalFlow.normalized,X,K,amount]
  · simp [counts]
  obtain ⟨_,_,_,hc,_,hb,_,_⟩ := params
  rw [counts,loads,hc,hb]
  simp [load,Arc.proposed,X,amount]
  norm_num

end Gadget

end
end Msverify.K3.Q1.Earlier

/- A twelve-destination graph with one shared sink. See Twelve.md. -/
import Msverify.Counterexample.ReduceGraph

namespace Msverify.Twelve

open Reduce (Letter Fork owner fork_sum letter_sum)

inductive House
  | a | c | d
  deriving DecidableEq, Fintype

inductive Place
  | J | V | U | T | R | P | Q
  deriving DecidableEq, Fintype

inductive Step
  | sJ | sV | VA | VU | UH | UT | TD | TR | RJ | RP | PA | PC | JQ | QC | QD
  deriving DecidableEq, Fintype

abbrev Index := (Bool × House) ⊕ Letter ⊕ Unit

inductive Node
  | source
  | small (i : Bool) (j : Place)
  | fork (u : Fork)
  | sink (j : Index)
  deriving DecidableEq, Fintype

abbrev Arc := (Bool × Step) ⊕ Fork ⊕ (Letter × Bool) ⊕ Bool

abbrev side (i : Bool) (e : Step) : Arc := .inl (i,e)
abbrev trunk (u : Fork) : Arc := .inr (.inl u)
abbrev leaf (j : Letter) (b : Bool) : Arc := .inr (.inr (.inl (j,b)))
abbrev exit (b : Bool) : Arc := .inr (.inr (.inr b))

abbrev privateSink (i : Bool) (j : House) : Index := .inl (i,j)
abbrev big (j : Letter) : Index := .inr (.inl j)
abbrev center : Index := .inr (.inr ())

open Node House Place Step Reduce.Letter Reduce.Fork

def parent : Fork → Node
  | ab | rest => source
  | cde | dbeac => fork rest
  | deIn => fork cde
  | de => fork deIn
  | beacIn => fork dbeac
  | beac => fork beacIn
  | eac => fork beac
  | ac => fork eac

def tail : Arc → Node
  | .inl (_,sJ) => source
  | .inl (_,sV) => source
  | .inl (i,VA) => small i V
  | .inl (i,VU) => small i V
  | .inl (i,UH) => small i U
  | .inl (i,UT) => small i U
  | .inl (i,TD) => small i T
  | .inl (i,TR) => small i T
  | .inl (i,RJ) => small i R
  | .inl (i,RP) => small i R
  | .inl (i,PA) => small i P
  | .inl (i,PC) => small i P
  | .inl (i,JQ) => small i J
  | .inl (i,QC) => small i Q
  | .inl (i,QD) => small i Q
  | .inr (.inl u) => parent u
  | .inr (.inr (.inl (j,b))) => fork (owner j b)
  | .inr (.inr (.inr _)) => fork deIn

def head : Arc → Node
  | .inl (i,sJ) => small i J
  | .inl (i,sV) => small i V
  | .inl (i,VA) => sink (privateSink i a)
  | .inl (i,VU) => small i U
  | .inl (_,UH) => sink center
  | .inl (i,UT) => small i T
  | .inl (i,TD) => sink (privateSink i d)
  | .inl (i,TR) => small i R
  | .inl (i,RJ) => small i J
  | .inl (i,RP) => small i P
  | .inl (i,PA) => sink (privateSink i a)
  | .inl (i,PC) => sink (privateSink i c)
  | .inl (i,JQ) => small i Q
  | .inl (i,QC) => sink (privateSink i c)
  | .inl (i,QD) => sink (privateSink i d)
  | .inr (.inl u) => fork u
  | .inr (.inr (.inl (j,_))) => sink (big j)
  | .inr (.inr (.inr true)) => sink center
  | .inr (.inr (.inr false)) => fork beacIn

def rank : Node → ℕ
  | source => 0
  | small _ V | fork ab | fork rest => 1
  | small _ U | fork cde | fork dbeac => 2
  | small _ T | fork deIn => 3
  | small _ R | fork de | fork beacIn => 4
  | small _ J | small _ P | fork beac => 5
  | small _ Q | fork eac => 6
  | fork ac => 7
  | sink _ => 8

theorem dag : IsRankedDAG tail head := by
  refine ⟨rank,?_⟩
  rintro (⟨i,k⟩|u|⟨j,b⟩|b)
  · cases k <;> simp [rank,tail,head]
  · cases u <;> simp [rank,tail,head,parent]
  · cases j <;> cases b <;> simp [rank,tail,head,owner]
  · cases b <;> simp [rank,tail,head]

def demand : Index → ℝ
  | .inl (_,c) => 92
  | .inr (.inl A) => 111
  | .inr (.inl E) => 83
  | _ => 137

def branchLoad : Fork → ℝ
  | ab | ac => 110
  | rest => 546
  | cde | dbeac => 273
  | deIn | beacIn => 219
  | de | eac => 138
  | beac => 249

def x : Arc → ℝ
  | .inl (_,sJ) => 44
  | .inl (_,sV) => 365
  | .inl (_,VA) => 92
  | .inl (_,VU) => 273
  | .inl (_,UH) => 43
  | .inl (_,UT) => 230
  | .inl (_,TD) => 92
  | .inl (_,TR) => 138
  | .inl (_,RJ) => 47
  | .inl (_,RP) => 91
  | .inl (_,PA) => 45
  | .inl (_,PC) => 46
  | .inl (_,JQ) => 91
  | .inl (_,QC) => 46
  | .inl (_,QD) => 45
  | .inr (.inl u) => branchLoad u
  | .inr (.inr (.inl (j,b))) => Reduce.leafLoad j (!b)
  | .inr (.inr (.inr true)) => 51
  | .inr (.inr (.inr false)) => 30

theorem demand_bounds (i : Index) : 83 ≤ demand i ∧ demand i ≤ 137 := by
  rcases i with ⟨_,j⟩|j|_ <;> (try cases j) <;> norm_num [demand]

theorem positive (e : Arc) : 0 < x e := by
  rcases e with ⟨i,k⟩|u|⟨j,b⟩|b
  · cases k <;> norm_num [x]
  · cases u <;> norm_num [x,branchLoad]
  · cases j <;> cases b <;> norm_num [x,Reduce.leafLoad]
  · cases b <;> norm_num [x]

theorem step_sum {M : Type*} [AddCommMonoid M] (f : Step → M) :
    ∑ u, f u = f sJ + (f sV + (f VA + (f VU + (f UH + (f UT + (f TD + (f TR + (f RJ + (f RP + (f PA + (f PC + (f JQ + (f QC + (f QD)))))))))))))) := by
  rw [show (Finset.univ : Finset Step) = {sJ,sV,VA,VU,UH,UT,TD,TR,RJ,RP,PA,PC,JQ,QC,QD} by decide]
  simp

theorem house_sum {M : Type*} [AddCommMonoid M] (f : House → M) :
    ∑ u, f u = f a + (f c + f d) := by
  rw [show (Finset.univ : Finset House) = {a,c,d} by decide]
  simp

def incidence (y : Arc → ℝ) : Node → ℝ
  | source => (∑ i, (y (side i sJ) + y (side i sV))) + (y (trunk ab) + y (trunk rest))
  | small i J => y (side i JQ) - (y (side i sJ) + y (side i RJ))
  | small i V => y (side i VA) + y (side i VU) - y (side i sV)
  | small i U => y (side i UH) + y (side i UT) - y (side i VU)
  | small i T => y (side i TD) + y (side i TR) - y (side i UT)
  | small i R => y (side i RJ) + y (side i RP) - y (side i TR)
  | small i P => y (side i PA) + y (side i PC) - y (side i RP)
  | small i Q => y (side i QC) + y (side i QD) - y (side i JQ)
  | fork ab => y (leaf A true) + y (leaf B true) - y (trunk ab)
  | fork rest => y (trunk cde) + y (trunk dbeac) - y (trunk rest)
  | fork cde => y (leaf C true) + y (trunk deIn) - y (trunk cde)
  | fork deIn => y (trunk de) + y (exit true) + y (exit false) - y (trunk deIn)
  | fork de => y (leaf D true) + y (leaf E true) - y (trunk de)
  | fork dbeac => y (leaf D false) + y (trunk beacIn) - y (trunk dbeac)
  | fork beacIn => y (trunk beac) - (y (trunk beacIn) + y (exit false))
  | fork beac => y (leaf B false) + y (trunk eac) - y (trunk beac)
  | fork eac => y (leaf E false) + y (trunk ac) - y (trunk eac)
  | fork ac => y (leaf A false) + y (leaf C false) - y (trunk ac)
  | sink (.inl (i,a)) => -(y (side i VA) + y (side i PA))
  | sink (.inl (i,c)) => -(y (side i PC) + y (side i QC))
  | sink (.inl (i,d)) => -(y (side i TD) + y (side i QD))
  | sink (.inr (.inl j)) => -(y (leaf j true) + y (leaf j false))
  | sink (.inr (.inr _)) => -(∑ i, y (side i UH)) - y (exit true)

set_option maxHeartbeats 3500000 in
theorem divergence (y : Arc → ℝ) (w : Node) :
    div tail head y w = incidence y w := by
  rcases w with _|⟨i,j⟩|u|(⟨i,j⟩|j|z)
  all_goals try cases i
  all_goals try cases j
  all_goals try cases u
  all_goals try cases z
  all_goals simp [div,Finset.sum_filter,Fintype.sum_sum_type,Fintype.sum_prod_type,
      step_sum,fork_sum,letter_sum,tail,head,parent,owner,side,trunk,leaf,exit,
      privateSink,big,center,incidence]
  all_goals ring

theorem balanced : FractionalMultiflow tail head source sink demand x := by
  refine ⟨fun e => (positive e).le,fun w => ?_⟩
  rw [divergence]
  have ht (j) : multiflowBalance source sink demand (sink j) = -demand j := by
    simp [multiflowBalance,realEndpointBalance]
  rcases w with _|⟨i,j⟩|u|(⟨i,j⟩|j|z)
  all_goals try rw [ht]
  all_goals try cases u
  all_goals try cases j
  all_goals simp [incidence,multiflowBalance,realEndpointBalance,
    Fintype.sum_sum_type,Fintype.sum_prod_type,letter_sum,house_sum,x,demand,branchLoad,
    Reduce.leafLoad]
  all_goals norm_num

end Msverify.Twelve

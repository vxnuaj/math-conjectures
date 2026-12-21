/- Two copies of the complemented graph and one five-demand tree.
   The two common destinations are reached through the hub. See Reduce.md. -/
import Msverify.Counterexample.Graph

namespace Msverify.Reduce

open BLRT (Kind kind_sum)

inductive Letter
  | A | B | C | D | E
  deriving DecidableEq, Fintype

inductive Fork
  | ab | rest | cde | deIn | de | dbeac | beacIn | beac | eac | ac
  deriving DecidableEq, Fintype

abbrev Index := (Bool × Bool) ⊕ Bool ⊕ Letter ⊕ Bool

inductive Node
  | source
  | top (i b : Bool)
  | bottom (i b : Bool)
  | branch (i b : Bool)
  | fork (u : Fork)
  | hub
  | sink (j : Index)
  deriving DecidableEq, Fintype

abbrev Arc := (Bool × Bool × Kind) ⊕ Fork ⊕ (Letter × Bool) ⊕ Bool ⊕ Bool

abbrev side (i b : Bool) (e : Kind) : Arc := .inl (i,b,e)
abbrev trunk (u : Fork) : Arc := .inr (.inl u)
abbrev leaf (j : Letter) (b : Bool) : Arc := .inr (.inr (.inl (j,b)))
abbrev exit (b : Bool) : Arc := .inr (.inr (.inr (.inl b)))
abbrev last (i : Bool) : Arc := .inr (.inr (.inr (.inr i)))

abbrev outer (i b : Bool) : Index := .inl (i,b)
abbrev mid (i : Bool) : Index := .inr (.inl i)
abbrev big (j : Letter) : Index := .inr (.inr (.inl j))
abbrev center (i : Bool) : Index := .inr (.inr (.inr i))

open Node BLRT.Kind Fork Letter

def parent : Fork → Node
  | ab | rest => source
  | cde | dbeac => fork rest
  | deIn => fork cde
  | de => fork deIn
  | beacIn => fork dbeac
  | beac => fork beacIn
  | eac => fork beac
  | ac => fork eac

/-- The first occurrence has index true. -/
def owner : Letter → Bool → Fork
  | A, true | B, true => ab
  | C, true => cde
  | D, true | E, true => de
  | D, false => dbeac
  | B, false => beac
  | E, false => eac
  | A, false | C, false => ac

def tail : Arc → Node
  | .inl (_,_,start) => source
  | .inl (i,b,short) | .inl (i,b,stem) => top i b
  | .inl (i,b,cross) | .inl (i,b,visit) => bottom i b
  | .inl (i,b,long) | .inl (i,b,middle) => branch i b
  | .inr (.inl u) => parent u
  | .inr (.inr (.inl (j,b))) => fork (owner j b)
  | .inr (.inr (.inr (.inl true))) => fork deIn
  | .inr (.inr (.inr (.inl false))) => fork beacIn
  | .inr (.inr (.inr (.inr _))) => hub

def head : Arc → Node
  | .inl (i,b,start) => top i b
  | .inl (i,b,short) => sink (outer i b)
  | .inl (i,b,stem) => bottom i b
  | .inl (i,b,cross) => branch i b
  | .inl (i,b,long) => sink (outer i (!b))
  | .inl (i,_,middle) => sink (mid i)
  | .inl (_,_,visit) => hub
  | .inr (.inl u) => fork u
  | .inr (.inr (.inl (j,_))) => sink (big j)
  | .inr (.inr (.inr (.inl _))) => hub
  | .inr (.inr (.inr (.inr i))) => sink (center i)

def rank : Node → ℕ
  | source => 0
  | top .. | fork ab | fork rest => 1
  | bottom .. | fork cde | fork dbeac => 2
  | branch .. | fork deIn | fork beacIn => 3
  | hub | fork de | fork beac => 4
  | fork eac => 5
  | fork ac => 6
  | sink _ => 7

theorem dag : IsRankedDAG tail head := by
  refine ⟨rank,?_⟩
  rintro (⟨i,b,k⟩|u|⟨j,b⟩|b|i)
  · cases k <;> simp [rank,tail,head]
  · cases u <;> simp [rank,tail,head,parent]
  · cases j <;> cases b <;> simp [rank,tail,head,owner]
  · cases b <;> simp [rank,tail,head]
  · simp [rank,tail,head]

def demand : Index → ℝ
  | .inr (.inl _) => 92
  | .inr (.inr (.inl A)) => 111
  | .inr (.inr (.inl E)) => 83
  | _ => 137

def branchLoad : Fork → ℝ
  | ab => 138
  | rest => 553
  | cde => 221
  | deIn => 138
  | de => 82
  | dbeac => 332
  | beacIn => 249
  | beac => 219
  | eac => 193
  | ac => 138

def leafLoad : Letter → Bool → ℝ
  | A, true => 27
  | A, false => 84
  | B, true => 111
  | B, false => 26
  | C, true => 83
  | C, false => 54
  | D, true => 54
  | D, false => 83
  | E, true => 28
  | E, false => 55

def x : Arc → ℝ
  | .inl (_,_,start) => 230
  | .inl (_,_,short) => 92
  | .inl (_,_,stem) => 138
  | .inl (_,_,cross) => 91
  | .inl (_,_,long) => 45
  | .inl (_,_,middle) => 46
  | .inl (_,_,visit) => 47
  | .inr (.inl u) => branchLoad u
  | .inr (.inr (.inl (j,b))) => leafLoad j b
  | .inr (.inr (.inr (.inl true))) => 56
  | .inr (.inr (.inr (.inl false))) => 30
  | .inr (.inr (.inr (.inr _))) => 137

theorem demand_bounds (j : Index) : 83 ≤ demand j ∧ demand j ≤ 137 := by
  rcases j with _|_|k|_ <;> (try cases k) <;> norm_num [demand]

theorem positive (a : Arc) : 0 < x a := by
  rcases a with ⟨_,_,k⟩|u|⟨j,b⟩|b|_
  · cases k <;> norm_num [x]
  · cases u <;> norm_num [x,branchLoad]
  · cases j <;> cases b <;> norm_num [x,leafLoad]
  · cases b <;> norm_num [x]
  · norm_num [x]

theorem fork_sum {R : Type*} [AddCommMonoid R] (f : Fork → R) :
    ∑ u, f u = f ab + (f rest + (f cde + (f deIn + (f de + (f dbeac +
      (f beacIn + (f beac + (f eac + f ac)))))))) := by
  rw [show (Finset.univ : Finset Fork) =
    {ab,rest,cde,deIn,de,dbeac,beacIn,beac,eac,ac} by decide]
  simp

theorem letter_sum {R : Type*} [AddCommMonoid R] (f : Letter → R) :
    ∑ j, f j = f A + (f B + (f C + (f D + f E))) := by
  rw [show (Finset.univ : Finset Letter) = {A,B,C,D,E} by decide]
  simp

def out (y : Arc → ℝ) : Fork → ℝ
  | ab => y (leaf A true) + y (leaf B true)
  | rest => y (trunk cde) + y (trunk dbeac)
  | cde => y (trunk deIn) + y (leaf C true)
  | deIn => y (trunk de) + y (exit true)
  | de => y (leaf D true) + y (leaf E true)
  | dbeac => y (trunk beacIn) + y (leaf D false)
  | beacIn => y (trunk beac) + y (exit false)
  | beac => y (trunk eac) + y (leaf B false)
  | eac => y (trunk ac) + y (leaf E false)
  | ac => y (leaf A false) + y (leaf C false)

def incidence (y : Arc → ℝ) : Node → ℝ
  | source => (∑ i, (y (side i true start) + y (side i false start))) +
      (y (trunk ab) + y (trunk rest))
  | top i b => y (side i b short) + y (side i b stem) - y (side i b start)
  | bottom i b => y (side i b cross) + y (side i b visit) - y (side i b stem)
  | branch i b => y (side i b long) + y (side i b middle) - y (side i b cross)
  | fork u => out y u - y (trunk u)
  | hub => (y (last true) + y (last false)) -
      ((∑ i, (y (side i true visit) + y (side i false visit))) + (y (exit true) + y (exit false)))
  | sink (.inl (i,b)) => -(y (side i b short) + y (side i (!b) long))
  | sink (.inr (.inl i)) => -(y (side i true middle) + y (side i false middle))
  | sink (.inr (.inr (.inl j))) => -(y (leaf j true) + y (leaf j false))
  | sink (.inr (.inr (.inr i))) => -y (last i)

set_option maxHeartbeats 2000000 in
theorem divergence (y : Arc → ℝ) (v : Node) :
    div tail head y v = incidence y v := by
  rcases v with _|⟨i,b⟩|⟨i,b⟩|⟨i,b⟩|u|_|(⟨i,b⟩|i|j|i) <;>
    (try cases b) <;> (try cases i) <;> (try cases u) <;> (try cases j) <;>
    simp [div,Finset.sum_filter,Fintype.sum_sum_type,Fintype.sum_prod_type,
      kind_sum,fork_sum,letter_sum,tail,head,parent,owner,side,trunk,leaf,exit,last,
      outer,mid,big,center,incidence,out]
  all_goals exact add_comm _ _

theorem balanced : FractionalMultiflow tail head source sink demand x := by
  refine ⟨fun a => (positive a).le,fun v => ?_⟩
  rw [divergence]
  have ht (j) : multiflowBalance source sink demand (sink j) = -demand j := by
    simp [multiflowBalance,realEndpointBalance]
  rcases v with _|⟨i,b⟩|⟨i,b⟩|⟨i,b⟩|u|_|(⟨i,b⟩|i|j|i)
  all_goals try rw [ht]
  all_goals try cases u
  all_goals try cases j
  all_goals simp [incidence,out,multiflowBalance,realEndpointBalance,
    Fintype.sum_sum_type,letter_sum,x,demand,branchLoad,leafLoad] <;> norm_num

end Msverify.Reduce

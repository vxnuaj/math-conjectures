/- Complement of the local leaf loads in the BLRT gadget. See Complement.md.
Here k counts central destinations, so there are k+1 copies. -/
import Msverify.Counterexample.Graph

namespace Msverify.Complement

open BLRT (Kind kind_sum)

abbrev Index (k : ℕ) := (Fin (k+1) × Bool) ⊕ Fin (k+1) ⊕ Fin k

inductive Node (k : ℕ)
  | source
  | top (i : Fin (k+1)) (b : Bool)
  | bottom (i : Fin (k+1)) (b : Bool)
  | branch (i : Fin (k+1)) (b : Bool)
  | hub
  | sink (j : Index k)
  deriving DecidableEq, Fintype

abbrev Arc (k : ℕ) := (Fin (k+1) × Bool × Kind) ⊕ Fin k
variable {k : ℕ}

abbrev side (i : Fin (k+1)) (b : Bool) (e : Kind) : Arc k := Sum.inl (i,b,e)
abbrev last (j : Fin k) : Arc k := Sum.inr j
abbrev outer (i : Fin (k+1)) (b : Bool) : Index k := Sum.inl (i,b)
abbrev mid (i : Fin (k+1)) : Index k := Sum.inr (Sum.inl i)
abbrev center (j : Fin k) : Index k := Sum.inr (Sum.inr j)

open Node BLRT.Kind

def tail : Arc k → Node k
  | .inl (_,_,start) => source
  | .inl (i,b,short) | .inl (i,b,stem) => top i b
  | .inl (i,b,visit) | .inl (i,b,cross) => bottom i b
  | .inl (i,b,long) | .inl (i,b,middle) => branch i b
  | .inr _ => hub

def head : Arc k → Node k
  | .inl (i,b,start) => top i b
  | .inl (i,b,short) => sink (outer i b)
  | .inl (i,b,stem) => bottom i b
  | .inl (i,b,cross) => branch i b
  | .inl (i,b,long) => sink (outer i (!b))
  | .inl (i,_,middle) => sink (mid i)
  | .inl (_,_,visit) => hub
  | .inr j => sink (center j)

def rank : Node k → ℕ
  | source => 0
  | top .. => 1
  | bottom .. => 2
  | branch .. | hub => 3
  | sink .. => 4

theorem dag : IsRankedDAG (tail (k := k)) head := by
  refine ⟨rank,?_⟩
  rintro (⟨i,b,e⟩|j)
  · cases e <;> simp [rank,tail,head]
  · simp [rank,tail,head]

def D (k : ℕ) : ℝ := 8 * (k : ℝ) + 8
def M (k : ℕ) : ℝ := 6 * (k : ℝ) + 4
def gap (k : ℕ) : ℝ := 9 * (k : ℝ) + 6

def demand : Index k → ℝ
  | .inl _ | .inr (.inr _) => D k
  | .inr (.inl _) => M k

def x : Arc k → ℝ
  | .inl (_,_,start) => 15 * (k : ℝ) + 10
  | .inl (_,_,short) => M k
  | .inl (_,_,stem) => gap k
  | .inl (_,_,cross) => 5 * (k : ℝ) + 6
  | .inl (_,_,long) => 2 * (k : ℝ) + 4
  | .inl (_,_,middle) => 3 * (k : ℝ) + 2
  | .inl (_,_,visit) => 4 * (k : ℝ)
  | .inr _ => D k

def incidence (y : Arc k → ℝ) : Node k → ℝ
  | source => ∑ i, (y (side i true start) + y (side i false start))
  | top i b => y (side i b short) + y (side i b stem) - y (side i b start)
  | bottom i b => y (side i b cross) + y (side i b visit) - y (side i b stem)
  | branch i b => y (side i b long) + y (side i b middle) - y (side i b cross)
  | hub => (∑ j, y (last j)) - ∑ i, (y (side i true visit) + y (side i false visit))
  | sink (.inl (i,b)) => -(y (side i b short) + y (side i (!b) long))
  | sink (.inr (.inl i)) => -(y (side i true middle) + y (side i false middle))
  | sink (.inr (.inr j)) => -y (last j)

theorem divergence (y : Arc k → ℝ) (v : Node k) :
    div tail head y v = incidence y v := by
  rcases v with _|⟨i,b⟩|⟨i,b⟩|⟨i,b⟩|_|(⟨i,b⟩|i|j) <;>
    (try cases b) <;>
    simp [div,Finset.sum_filter,Fintype.sum_sum_type,Fintype.sum_prod_type,
      kind_sum,tail,head,side,last,outer,mid,center,incidence,Finset.sum_add_distrib]

theorem demand_bounds (hk : 2 ≤ k) (i : Index k) :
    0 < demand i ∧ M k ≤ demand i ∧ demand i ≤ D k ∧ D k < 2 * M k := by
  have h : (2 : ℝ) ≤ k := by exact_mod_cast hk
  rcases i with _|_|_ <;> unfold demand M D <;> constructor <;>
    first | linarith | (refine ⟨?_,?_,?_⟩ <;> linarith)

theorem positive (hk : 2 ≤ k) (a : Arc k) : 0 < x a := by
  have h : (2 : ℝ) ≤ k := by exact_mod_cast hk
  rcases a with ⟨i,b,e⟩|j
  · cases e <;> simp only [x,M,gap] <;> linarith
  · simp only [x,D]; linarith

theorem balanced (hk : 2 ≤ k) :
    FractionalMultiflow tail head (source (k := k)) sink demand x := by
  refine ⟨fun a => (positive hk a).le,fun v => ?_⟩
  rw [divergence]
  have ht : ∀ j : Index k, multiflowBalance source sink demand (sink j) = -demand j := by
    intro j
    simp [multiflowBalance,realEndpointBalance]
  rcases v with _|⟨i,b⟩|⟨i,b⟩|⟨i,b⟩|_|j
  · simp [incidence,multiflowBalance,realEndpointBalance,Fintype.sum_sum_type,
      x,demand,D,M]
    ring
  · simp [incidence,multiflowBalance,realEndpointBalance,x,M,gap]; ring
  · simp [incidence,multiflowBalance,realEndpointBalance,x,gap]; ring
  · simp [incidence,multiflowBalance,realEndpointBalance,x]; ring
  · simp [incidence,multiflowBalance,realEndpointBalance,x,D]; ring
  · rw [ht]
    rcases j with ⟨i,b⟩|i|j <;> simp [incidence,x,demand,M,D] <;> try ring

end Msverify.Complement

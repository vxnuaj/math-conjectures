/- Four local networks. Two have a common middle destination. -/
import Msverify.Question

namespace Msverify.Share

abbrev Index := (Fin 4 × Bool) ⊕ Fin 3 ⊕ Fin 3

inductive Node
  | source | hub
  | X (i : Fin 4) | Y (i : Fin 4) | J (i : Fin 4)
  | Z (i : Fin 4) | R (i : Fin 4) | S (i : Fin 4)
  | sink (j : Index)
  deriving DecidableEq, Fintype

inductive Kind
  | left | bypass | trunk | feed | stem | link | start
  | xa | sa | yb | zb | xt | yt | visit
  deriving DecidableEq, Fintype

abbrev Arc := (Fin 4 × Kind) ⊕ Fin 3
abbrev edge (i : Fin 4) (k : Kind) : Arc := Sum.inl (i,k)
abbrev last (j : Fin 3) : Arc := Sum.inr j
abbrev outer (i : Fin 4) (b : Bool) : Index := Sum.inl (i,b)
abbrev mid (j : Fin 3) : Index := Sum.inr (Sum.inl j)
abbrev center (j : Fin 3) : Index := Sum.inr (Sum.inr j)

open Node Kind

def label : Fin 4 → Fin 3 := ![0,0,1,2]

def tail : Arc → Node
  | .inl (_,left) | .inl (_,bypass) | .inl (_,start) => source
  | .inl (i,xa) | .inl (i,xt) => X i
  | .inl (i,yb) | .inl (i,yt) => Y i
  | .inl (i,trunk) => J i
  | .inl (i,link) | .inl (i,zb) => Z i
  | .inl (i,stem) | .inl (i,visit) => R i
  | .inl (i,feed) | .inl (i,sa) => S i
  | .inr _ => hub

def head : Arc → Node
  | .inl (i,left) => X i
  | .inl (i,bypass) | .inl (i,feed) => J i
  | .inl (i,trunk) => Y i
  | .inl (i,start) => Z i
  | .inl (i,link) => R i
  | .inl (i,stem) => S i
  | .inl (i,xa) | .inl (i,sa) => sink (outer i false)
  | .inl (i,yb) | .inl (i,zb) => sink (outer i true)
  | .inl (i,xt) | .inl (i,yt) => sink (mid (label i))
  | .inl (_,visit) => hub
  | .inr j => sink (center j)

def rank : Node → ℕ
  | source => 0
  | X _ | Z _ => 1
  | R _ => 2
  | S _ | hub => 3
  | J _ => 4
  | Y _ => 5
  | sink _ => 6

theorem dag : IsRankedDAG tail head := by
  refine ⟨rank,?_⟩
  rintro (⟨i,k⟩|j)
  · cases k <;> simp [rank,tail,head]
  · simp [rank,tail,head]

def M (j : Fin 3) : ℝ := if j = 0 then 160 else 134

def demand : Index → ℝ
  | .inl _ | .inr (.inr _) => 200
  | .inr (.inl j) => M j

def split (i : Fin 4) (a b : ℝ) : ℝ := if label i = 0 then a else b

def x : Arc → ℝ
  | .inl (_,left) | .inl (_,trunk) => 201
  | .inl (i,bypass) => split i 42 68
  | .inl (i,feed) => split i 159 133
  | .inl (i,stem) => split i 198 199
  | .inl (i,link) => split i 362 335
  | .inl (_,start) => 401
  | .inl (i,xa) | .inl (i,yb) => split i 161 134
  | .inl (i,sa) | .inl (i,zb) => split i 39 66
  | .inl (i,xt) | .inl (i,yt) => split i 40 67
  | .inl (i,visit) => split i 164 136
  | .inr _ => 200

theorem kind_sum {G : Type*} [AddCommMonoid G] (f : Kind → G) :
    ∑ e, f e = f left + (f bypass + (f trunk + (f feed + (f stem + (f link + (f start +
      (f xa + (f sa + (f yb + (f zb + (f xt + (f yt + f visit)))))))))))) := by
  rw [show (Finset.univ : Finset Kind) =
    {left,bypass,trunk,feed,stem,link,start,xa,sa,yb,zb,xt,yt,visit} by decide]
  simp

def incidence (y : Arc → ℝ) : Node → ℝ
  | source => ∑ i, (y (edge i left) + (y (edge i bypass) + y (edge i start)))
  | hub => (∑ j, y (last j)) - ∑ i, y (edge i visit)
  | X i => y (edge i xa) + y (edge i xt) - y (edge i left)
  | Y i => y (edge i yb) + y (edge i yt) - y (edge i trunk)
  | J i => y (edge i trunk) - (y (edge i bypass) + y (edge i feed))
  | Z i => y (edge i link) + y (edge i zb) - y (edge i start)
  | R i => y (edge i stem) + y (edge i visit) - y (edge i link)
  | S i => y (edge i feed) + y (edge i sa) - y (edge i stem)
  | sink (.inl (i,false)) => -(y (edge i xa) + y (edge i sa))
  | sink (.inl (i,true)) => -(y (edge i yb) + y (edge i zb))
  | sink (.inr (.inl j)) => - ∑ i, if label i = j then y (edge i xt) + y (edge i yt) else 0
  | sink (.inr (.inr j)) => -y (last j)

set_option maxHeartbeats 1000000 in
theorem divergence (y : Arc → ℝ) (v : Node) :
    div tail head y v = incidence y v := by
  rcases v with _|_|i|i|i|i|i|i|(⟨i,b⟩|j|j) <;> (try cases b) <;>
    simp [div,Finset.sum_filter,Fintype.sum_sum_type,Fintype.sum_prod_type,
      kind_sum,tail,head,edge,last,outer,mid,center,incidence,Finset.sum_add_distrib,
      ite_add_zero]

theorem demand_bounds (i : Index) : 134 ≤ demand i ∧ demand i ≤ 200 := by
  rcases i with _|j|_ <;> norm_num [demand,M]
  split <;> norm_num

theorem positive (a : Arc) : 0 < x a := by
  rcases a with ⟨i,k⟩|j
  · cases k <;> norm_num [x,split] <;> split <;> norm_num
  · norm_num [x]

theorem four {G : Type*} [AddCommMonoid G] (f : Fin 4 → G) :
    ∑ i, f i = f 0 + (f 1 + (f 2 + f 3)) := by
  simp [Fin.sum_univ_succ]

theorem balanced : FractionalMultiflow tail head source sink demand x := by
  refine ⟨fun e => (positive e).le,fun v => ?_⟩
  rw [divergence]
  have ht (j) : multiflowBalance source sink demand (sink j) = -demand j := by
    simp [multiflowBalance,realEndpointBalance]
  rcases v with _|_|i|i|i|i|i|i|(⟨i,b⟩|j|j)
  · simp [incidence,multiflowBalance,realEndpointBalance,Fintype.sum_sum_type,
      x,demand,M,four,Fin.sum_univ_three,split,label,Matrix.cons_val]
    norm_num [show (2 : Fin 3) ≠ 0 by decide]
  · simp [incidence,multiflowBalance,realEndpointBalance,x,four,split,label,Matrix.cons_val]
    norm_num
  all_goals try (rw [ht])
  all_goals try cases b
  all_goals try fin_cases j
  all_goals simp [incidence,multiflowBalance,realEndpointBalance,x,demand,M,four,split,label,Matrix.cons_val,
    show (2 : Fin 3) ≠ 0 by decide,show (1 : Fin 3) ≠ 2 by decide,show (2 : Fin 3) ≠ 1 by decide]
  all_goals (try split_ifs) <;> norm_num

end Msverify.Share

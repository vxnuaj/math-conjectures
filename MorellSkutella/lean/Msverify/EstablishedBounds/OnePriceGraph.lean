/- Two affine load vectors on the same eighteen vertices. -/
import Msverify.EstablishedBounds.Separation
namespace Msverify.OnePrice

abbrev Node := Fin 18
abbrev Arc := Fin 24

abbrev source : Node := 0
def sink (i : Fin 3) : Node := ⟨15 + i.val,by omega⟩
def qty (i : Fin 3) : ℕ := if i = 1 then 14 else 18
def inc (i : Fin 3) : ℕ := if i = 1 then 3 else 4
noncomputable def demand (n : ℝ) (i : Fin 3) : ℝ := qty i + n * inc i

def tail : Arc → Node := ![14,12,11,13,7,10,2,9,10,6,5,9,8,1,7,4,1,5,3,0,3,2,1,0]
def head : Arc → Node := ![15,16,17,14,14,13,13,12,12,10,11,11,9,8,8,7,6,6,5,4,4,3,2,1]
def base : Arc → ℕ := ![18,14,18,14,4,10,4,5,9,19,4,14,19,6,13,17,6,13,17,1,16,33,37,49]
def growth : Arc → ℕ := ![4,3,4,3,1,2,1,1,2,4,1,3,4,1,3,4,1,3,4,1,3,7,8,10]
noncomputable def x (n : ℝ) (a : Arc) : ℝ := base a + n * growth a

def endpoints : List (Finset Arc × Finset Arc) := [
  ({19,23},∅),({13,16,22},{23}),({6,21},{22}),
  ({18,20},{21}),({15},{19,20}),({10,17},{18}),
  ({9},{16,17}),({4,14},{15}),({12},{13,14}),
  ({7,11},{12}),({5,8},{9}),({2},{10,11}),
  ({1},{7,8}),({3},{5,6}),({0},{3,4}),
  (∅,{0}),(∅,{1}),(∅,{2})]
def atNode (v : Node) := endpoints[v.val]'(by exact v.isLt)

set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

theorem acyclic : C1.Acyclic tail head := by
  apply (C1.ranked_iff_acyclic _ _).mp
  exact ⟨Fin.val,by decide +kernel⟩

theorem distinct : Function.Injective sink :=
  fun i j h => Fin.ext (Nat.add_left_cancel (congrArg Fin.val h : 15+i.val = 15+j.val))

theorem off : ∀ i, sink i ≠ source := by decide +kernel
theorem positive {n : ℝ} (hn : 0 ≤ n) (a : Arc) : 0 < x n a :=
  add_pos_of_pos_of_nonneg (Nat.cast_pos.mpr ((by decide +kernel : ∀ e, 0 < base e) a))
    (mul_nonneg hn (Nat.cast_nonneg _))

theorem incidence_ok : ∀ (v : Node) (e : Arc),
    (tail e = v ↔ e ∈ (atNode v).1) ∧ (head e = v ↔ e ∈ (atNode v).2) := by
  decide +kernel

theorem divergence (y : Arc → ℝ) (v : Node) :
    div tail head y v = (∑ a ∈ (atNode v).1, y a) - ∑ a ∈ (atNode v).2, y a := by
  have out : Finset.univ.filter (fun a => tail a = v) = (atNode v).1 := by
    ext a
    simpa using (incidence_ok v a).1
  have inn : Finset.univ.filter (fun a => head a = v) = (atNode v).2 := by
    ext a
    simpa using (incidence_ok v a).2
  rw [div,out,inn]

def Balances (y : Arc → ℕ) (d : Fin 3 → ℕ) : Prop :=
  ∀ v : Node, (∑ a ∈ (atNode v).1, y a) +
      (∑ i, if v = sink i then d i else 0) =
    (∑ a ∈ (atNode v).2, y a) + (∑ i : Fin 3, if v = source then d i else 0)

theorem base_ok : Balances base qty := by unfold Balances; decide +kernel
theorem growth_ok : Balances growth inc := by unfold Balances; decide +kernel

theorem cast_balance {y : Arc → ℕ} {d : Fin 3 → ℕ} (h : Balances y d) (v : Node) :
    div tail head (fun e => (y e:ℝ)) v =
      multiflowBalance source sink (fun i => (d i:ℝ)) v := by
  rw [divergence,multiflowBalance]
  have hh := congrArg (Nat.cast : ℕ → ℝ) (h v)
  push_cast at hh
  simp only [realEndpointBalance,Finset.sum_sub_distrib]
  linarith

theorem equation {n : ℝ} (hn : 0 ≤ n) :
    C1.EquationOne tail head source sink (demand n) (x n) := by
  rw [C1.equationOne_iff distinct off]
  refine ⟨fun a => (positive hn a).le,fun v => ?_⟩
  have b := cast_balance base_ok v
  have g := cast_balance growth_ok v
  have he (i) : realEndpointBalance source (sink i) (demand n i) v =
      realEndpointBalance source (sink i) (qty i) v +
       n * realEndpointBalance source (sink i) (inc i) v := by
    unfold realEndpointBalance demand
    split_ifs <;> ring
  rw [multiflowBalance]
  simp_rw [he]
  rw [Finset.sum_add_distrib,← Finset.mul_sum]
  change _ = multiflowBalance source sink (fun i => (qty i:ℝ)) v +
    n * multiflowBalance source sink (fun i => (inc i:ℝ)) v
  rw [← b,← g]
  simp only [div,x,Finset.sum_add_distrib,← Finset.mul_sum]
  ring

end Msverify.OnePrice

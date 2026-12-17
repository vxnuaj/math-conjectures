/- A fixed acyclic block, with two independent nonnegative integral parameters. -/
import Msverify.K3.Independent.EightGraph
import Msverify.EstablishedBounds.Separation

namespace Msverify.Toll

open Finset

def w (n : ℕ) (i : Fin 3) : ℤ := (if i = 2 then 38 else 49) + n
def amount {A : Type} (n : ℕ) (f : Fin 3 → A → ℤ) (e : A) : ℤ :=
  ∑ i, w n i * f i e

def bit {A : Type} (f : Fin 3 → A → ℤ) : Prop := ∀ i e, f i e = 0 ∨ f i e = 1
def within {A : Type} (n : ℕ) (x : A → ℤ) (f : Fin 3 → A → ℤ) : Prop :=
  ∀ e, |amount n f e - x e| ≤ 49 + (n:ℤ)

abbrev Place := Fin 50
abbrev Wire := Fin 74
def exits (i : Fin 3) : Place := ![47,48,49] i

def u : Wire → Place := ![
  0,0,0,1,1,2,2,3,3,4,5,5,6,7,7,
  8,9,9,10,11,11,12,13,14,14,15,15,16,16,17,
  18,18,19,20,20,21,21,22,22,23,24,25,25,26,27,
  27,28,29,29,30,30,31,32,32,33,34,34,35,36,36,
  37,37,38,38,39,40,41,41,42,43,43,44,45,46]
def v : Wire → Place := ![
  1,2,17,4,12,3,6,4,8,5,6,10,7,8,13,
  9,10,12,11,13,23,13,14,15,19,16,48,17,26,18,
  19,48,20,21,28,22,23,24,29,24,25,26,28,27,31,
  35,29,30,33,31,39,32,33,42,34,35,48,36,37,45,
  38,39,40,44,40,41,42,45,43,44,47,46,46,49]
def base : Wire → ℤ := ![
  48,48,40,37,11,37,11,13,24,50,26,24,37,26,11,
  50,13,37,37,29,8,48,88,50,38,37,13,10,27,50,
  29,21,67,48,19,37,11,31,6,19,50,21,29,48,37,
  11,48,37,17,13,24,50,33,17,50,48,2,59,48,11,
  35,13,13,22,37,50,12,38,29,28,1,50,49,99]
def more : Wire → ℤ := ![
  1,1,1,1,0,1,0,0,1,1,0,1,0,0,0,
  1,0,1,1,1,0,1,2,1,1,1,0,0,1,1,
  0,1,1,1,0,0,1,0,0,1,1,0,1,1,1,
  0,1,1,0,0,1,1,1,0,1,1,0,1,1,0,
  1,0,0,1,1,1,0,1,0,0,0,1,1,2]
def prior : Wire → ℤ := ![
  1,1,0,1,0,1,0,0,1,1,0,1,0,0,0,
  1,0,1,1,1,0,1,2,1,1,1,0,1,0,1,
  1,0,2,1,1,0,1,0,0,1,1,1,0,1,1,
  0,1,1,0,0,1,1,1,0,1,1,0,1,1,0,
  1,0,0,1,1,1,0,1,0,0,0,1,1,2]

def x (k j : ℕ) (e : Wire) : ℤ := base e + k * more e + j * prior e

def table : List (Finset Wire × Finset Wire) := [
  ({0,1,2},∅),({3,4},{0}),({5,6},{1}),
  ({7,8},{5}),({9},{3,7}),({10,11},{9}),
  ({12},{6,10}),({13,14},{12}),({15},{8,13}),
  ({16,17},{15}),({18},{11,16}),({19,20},{18}),
  ({21},{4,17}),({22},{14,19,21}),({23,24},{22}),
  ({25,26},{23}),({27,28},{25}),({29},{2,27}),
  ({30,31},{29}),({32},{24,30}),({33,34},{32}),
  ({35,36},{33}),({37,38},{35}),({39},{20,36}),
  ({40},{37,39}),({41,42},{40}),({43},{28,41}),
  ({44,45},{43}),({46},{34,42}),({47,48},{38,46}),
  ({49,50},{47}),({51},{44,49}),({52,53},{51}),
  ({54},{48,52}),({55,56},{54}),({57},{45,55}),
  ({58,59},{57}),({60,61},{58}),({62,63},{60}),
  ({64},{50,61}),({65},{62,64}),({66,67},{65}),
  ({68},{53,66}),({69,70},{68}),({71},{63,69}),
  ({72},{59,67}),({73},{71,72}),(∅,{70}),
  (∅,{26,31,56}),(∅,{73})]
def atNode (z : Place) := table[z.val]'(by exact z.isLt)
def net (f : Wire → ℤ) (z : Place) :=
  (∑ e ∈ (atNode z).1, f e) - ∑ e ∈ (atNode z).2, f e

set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

theorem dag : IsRankedDAG u v := ⟨Fin.val,by decide +kernel⟩

theorem net_eq (f : Wire → ℤ) (z : Place) : div u v f z = net f z := by
  have ok : ∀ z e, (u e = z ↔ e ∈ (atNode z).1) ∧ (v e = z ↔ e ∈ (atNode z).2) := by
    decide +kernel
  have out : univ.filter (fun e => u e = z) = (atNode z).1 := by
    ext e
    simpa using (ok z e).1
  have inn : univ.filter (fun e => v e = z) = (atNode z).2 := by
    ext e
    simpa using (ok z e).2
  rw [div,out,inn,net]

theorem positive (k j : ℕ) (e : Wire) : 0 < x k j e := by
  have ok : ∀ a, 0 < base a ∧ 0 ≤ more a ∧ 0 ≤ prior a := by decide +kernel
  obtain ⟨h,b,c⟩ := ok e
  unfold x
  exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg h (mul_nonneg (by omega) b))
    (mul_nonneg (by omega) c)

def boundary (a b c d : ℤ) (z : Place) :=
  (if z = 0 then a else 0) - (if z = 47 then b else 0) -
    (if z = 48 then c else 0) - (if z = 49 then d else 0)

theorem balance (k j : ℕ) (z : Place) :
    div u v (x k j) z = boundary (136+3*k+2*j) 1 (36+k) (99+2*k+2*j) z := by
  have a : ∀ z, net base z = boundary 136 1 36 99 z := by decide +kernel
  have b : ∀ z, net more z = boundary 3 0 1 2 z := by decide +kernel
  have c : ∀ z, net prior z = boundary 2 0 0 2 z := by decide +kernel
  have ne : net (x k j) z = net base z + k * net more z + j * net prior z := by
    simp only [net,x,sum_add_distrib,← Finset.mul_sum]
    ring
  rw [net_eq,ne,a,b,c]
  unfold boundary
  split_ifs <;> ring

def walk : Fin 3 → List Wire := ![
  [0,3,9,10,12,14,22,23,25,28,43,45,57,58,60,63,71,73],
  [2,29,30,32,33,35,38,47,50,64,65,67,72,73],
  [1,5,8,15,16,18,20,39,40,41,43,44,51,52,54,55,57,59,72,73]]
def witness (i : Fin 3) (e : Wire) : ℤ := if e ∈ walk i then 1 else 0
theorem bits : bit witness := by unfold bit; decide +kernel

theorem witness_flow (i : Fin 3) (z : Place) :
    div u v (witness i) z = endpointBalance 0 49 1 z := by
  rw [net_eq]
  exact (by decide +kernel : ∀ i z, net (witness i) z = endpointBalance 0 49 1 z) i z

def number {A : Type} (f : Fin 3 → A → ℤ) (e : A) := ∑ i, f i e

theorem expand {A : Type} (k j : ℕ) (f : Fin 3 → A → ℤ) (e : A) :
    amount (k+j) f e = amount 0 f e + k * number f e + j * number f e := by
  simp [amount,number,w,Fin.sum_univ_three]
  ring

theorem witness_strict (k j : ℕ) (e : Wire) :
    |amount (k+j) witness e - x k j e| < 49 + ((k+j:ℕ):ℤ) := by
  have ok : ∀ a, |amount 0 witness a - base a| < 49 ∧
      |number witness a - more a| ≤ 1 ∧ |number witness a - prior a| ≤ 1 := by
    decide +kernel
  obtain ⟨ha,hb,hc⟩ := ok e
  rw [expand,x]
  rw [abs_lt] at ha ⊢
  rw [abs_le] at hb hc
  have h0 : 0 ≤ (k:ℤ) := by omega
  have h1 : 0 ≤ (j:ℤ) := by omega
  push_cast
  constructor <;> nlinarith

end Msverify.Toll

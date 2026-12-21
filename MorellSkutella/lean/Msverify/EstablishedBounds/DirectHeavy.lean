/- An asymptotic price of three halves on a single direct arc.
   See DirectHeavy.md. The integers 15,16,17,18,19 denote M,A,H,B,s. -/
import Msverify.K3.Independent.EightGraph
import Msverify.EstablishedBounds.CostQuestion

namespace Msverify.DirectHeavy
open Finset EstablishedBounds

abbrev V := Fin 20
abbrev E := Fin 28

def u : E → V := ![1,4,0,2,10,7,2,3,5,4,6,12,6,7,8,9,13,14,10,11,13,12,14,19,19,15,12,19]
def v : E → V := ![16,17,18,0,0,1,1,2,3,3,4,5,5,6,7,15,8,9,9,10,11,11,12,13,14,8,15,17]
def rank : V → ℕ := ![16,15,14,13,12,11,10,9,8,6,5,4,3,2,1,7,17,18,19,0]
def target : Fin 3 → V := ![16,17,18]
def d (q : ℤ) : Fin 3 → ℤ := ![3*q,3*q,2*q+2]
def x (q : ℤ) : E → ℤ := ![
  3*q,q-4,2*q+2,q+1,q+1,q,2*q,
  3*q+1,2*q-3,q+4,2*q,q-2,q-1,3*q-1,
  4*q-1,3*q-2,q-2,q-2,2*q,3*q+1,2*q+1,
  q,2*q+1,3*q-1,3*q-1,3*q+1,3,2*q+4]

theorem ranked : IsRankedDAG u v := ⟨rank,by decide +kernel⟩
theorem distinct : Function.Injective target := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide
theorem off : ∀ i, target i ≠ 19 := by decide

def inc : V → Finset E × Finset E := ![
  ({2},{3,4}),
  ({0},{5,6}),
  ({3,6},{7}),
  ({7},{8,9}),
  ({1,9},{10}),
  ({8},{11,12}),
  ({10,12},{13}),
  ({5,13},{14}),
  ({14},{16,25}),
  ({15},{17,18}),
  ({4,18},{19}),
  ({19},{20,21}),
  ({11,21,26},{22}),
  ({16,20},{23}),
  ({17,22},{24}),
  ({25},{15,26}),
  (∅,{0}),
  (∅,{1,27}),
  (∅,{2}),
  ({23,24,27},∅)]

def net (f : E → ℤ) : V → ℤ := ![
  f 2 - (f 3 + f 4),
  f 0 - (f 5 + f 6),
  (f 3 + f 6) - f 7,
  f 7 - (f 8 + f 9),
  (f 1 + f 9) - f 10,
  f 8 - (f 11 + f 12),
  (f 10 + f 12) - f 13,
  (f 5 + f 13) - f 14,
  f 14 - (f 16 + f 25),
  f 15 - (f 17 + f 18),
  (f 4 + f 18) - f 19,
  f 19 - (f 20 + f 21),
  (f 11 + f 21 + f 26) - f 22,
  (f 16 + f 20) - f 23,
  (f 17 + f 22) - f 24,
  f 25 - (f 15 + f 26),
  0 - f 0,
  0 - (f 1 + f 27),
  0 - f 2,
  (f 23 + f 24 + f 27) - 0]

set_option maxHeartbeats 2000000
set_option maxRecDepth 5000

theorem net_eq (f : E → ℤ) (z : V) : div u v f z = net f z := by
  have t : ∀ z e, (u e = z ↔ e ∈ (inc z).1) ∧ (v e = z ↔ e ∈ (inc z).2) := by
    decide +kernel
  have out : univ.filter (fun e => u e = z) = (inc z).1 := by
    ext e
    simpa using (t z e).1
  have inn : univ.filter (fun e => v e = z) = (inc z).2 := by
    ext e
    simpa using (t z e).2
  rw [div,out,inn]
  fin_cases z <;> simp +decide [net,inc] <;> ring

noncomputable def demand (q : ℤ) (i : Fin 3) : ℝ := d q i
noncomputable def ref (q : ℤ) (e : E) : ℝ := x q e
noncomputable def price (e : E) : ℝ := if e = 27 then 1 else 0

theorem price_eq (y : E → ℝ) : cost price y = y 27 := by simp [cost,price]

theorem positive {q : ℤ} (hq : 5 ≤ q) (e : E) : 0 < x q e := by
  fin_cases e <;> simp [x] <;> omega

theorem input {q : ℤ} (hq : 5 ≤ q) : C1.EquationOne u v 19 target (demand q) (ref q) := by
  rw [C1.equationOne_iff distinct off]
  refine ⟨fun a => (Int.cast_pos.mpr (positive hq a)).le,?_⟩
  intro z
  have t : div u v (x q) z = intMultiflowBalance 19 target (d q) z := by
    rw [net_eq]
    fin_cases z <;> simp +decide [net,x,intMultiflowBalance,Fin.sum_univ_three,
        d,endpointBalance,target] <;> omega
  have h := congrArg (Int.cast : ℤ → ℝ) t
  simpa [div,ref,demand,intMultiflowBalance,multiflowBalance,endpointBalance,
    realEndpointBalance] using h

theorem largest {q : ℤ} (hq : 5 ≤ q) : C1.largest (demand q) = 3 * (q:ℝ) := by
  apply le_antisymm
  · refine sup'_le _ _ (fun i _ => ?_)
    have h : (5:ℝ) ≤ q := by exact_mod_cast hq
    fin_cases i <;> norm_num [demand,d]
    linarith
  rw [show 3*(q:ℝ) = demand q 0 by norm_num [demand,d]]
  exact le_sup' (demand q) (mem_univ _)

abbrev Plan := Routing u v 19 target

def load (q : ℤ) (p : Plan) (e : E) :=
  3*q*(p 0).flow e + 3*q*(p 1).flow e + (2*q+2)*(p 2).flow e

theorem cast_load (q : ℤ) (p : Plan) (e : E) :
    routingLoad u v (demand q) p e = load q p e := by
  simp [load,routingLoad,demand,d,Fin.sum_univ_three]

-- Aggregate the heavy flow into a and keep the light path b separate.
def balance (f : E → ℤ) (i j k : ℤ) : Prop :=
  ∀ z, net f z = endpointBalance 19 16 i z + endpointBalance 19 17 j z +
    endpointBalance 19 18 k z

theorem bottleneck (a b : E → ℤ) (aeq : balance a 1 1 0) (beq : balance b 0 0 1)
    (na : ∀ e, 0 ≤ a e) (nb : ∀ e, 0 ≤ b e)
    (az : a 27 = 0) (bz : b 27 = 0)
    (u7 : 1 ≤ a 7 + b 7) (u19 : 1 ≤ a 19 + b 19) (u25 : 1 ≤ a 25 + b 25)
    (h13 : a 13 ≤ 1) (h15 : a 15 ≤ 1) (h23 : a 23 ≤ 1) (h24 : a 24 ≤ 1)
    (t8 : a 8 + b 8 ≤ 1) (t10 : a 10 + b 10 ≤ 1)
    (t20 : a 20 + b 20 ≤ 1) (t22 : a 22 + b 22 ≤ 1)
    (t14 : a 14 + b 14 ≤ 2) : False := by
  have a0 : a 2 - (a 3 + a 4) = 0 := aeq 0
  have a1 : a 0 - (a 5 + a 6) = 0 := aeq 1
  have a2 : (a 3 + a 6) - a 7 = 0 := aeq 2
  have a3 : a 7 - (a 8 + a 9) = 0 := aeq 3
  have a4 : (a 1 + a 9) - a 10 = 0 := aeq 4
  have a5 : a 8 - (a 11 + a 12) = 0 := aeq 5
  have a6 : (a 10 + a 12) - a 13 = 0 := aeq 6
  have a7 : (a 5 + a 13) - a 14 = 0 := aeq 7
  have a8 : a 14 - (a 16 + a 25) = 0 := aeq 8
  have a9 : a 15 - (a 17 + a 18) = 0 := aeq 9
  have a10 : (a 4 + a 18) - a 19 = 0 := aeq 10
  have a11 : a 19 - (a 20 + a 21) = 0 := aeq 11
  have a12 : (a 11 + a 21 + a 26) - a 22 = 0 := aeq 12
  have a13 : (a 16 + a 20) - a 23 = 0 := aeq 13
  have a14 : (a 17 + a 22) - a 24 = 0 := aeq 14
  have a15 : a 25 - (a 15 + a 26) = 0 := aeq 15
  have a16 : 0 - a 0 = -1 := aeq 16
  have a17 : 0 - (a 1 + a 27) = -1 := aeq 17
  have a18 : 0 - a 2 = 0 := aeq 18
  have b0 : b 2 - (b 3 + b 4) = 0 := beq 0
  have b1 : b 0 - (b 5 + b 6) = 0 := beq 1
  have b2 : (b 3 + b 6) - b 7 = 0 := beq 2
  have b3 : b 7 - (b 8 + b 9) = 0 := beq 3
  have b4 : (b 1 + b 9) - b 10 = 0 := beq 4
  have b5 : b 8 - (b 11 + b 12) = 0 := beq 5
  have b6 : (b 10 + b 12) - b 13 = 0 := beq 6
  have b7 : (b 5 + b 13) - b 14 = 0 := beq 7
  have b8 : b 14 - (b 16 + b 25) = 0 := beq 8
  have b9 : b 15 - (b 17 + b 18) = 0 := beq 9
  have b10 : (b 4 + b 18) - b 19 = 0 := beq 10
  have b11 : b 19 - (b 20 + b 21) = 0 := beq 11
  have b12 : (b 11 + b 21 + b 26) - b 22 = 0 := beq 12
  have b13 : (b 16 + b 20) - b 23 = 0 := beq 13
  have b14 : (b 17 + b 22) - b 24 = 0 := beq 14
  have b15 : b 25 - (b 15 + b 26) = 0 := beq 15
  have b16 : 0 - b 0 = 0 := beq 16
  have b17 : 0 - (b 1 + b 27) = 0 := beq 17
  have b18 : 0 - b 2 = -1 := beq 18
  have na3 := na 3
  have na4 := na 4
  have na7 := na 7
  have na9 := na 9
  have na12 := na 12
  have na17 := na 17
  have na18 := na 18
  have na20 := na 20
  have na21 := na 21
  have na26 := na 26
  have nb5 := nb 5
  have nb6 := nb 6
  have nb7 := nb 7
  have nb9 := nb 9
  have nb11 := nb 11
  have nb12 := nb 12
  have nb18 := nb 18
  have nb20 := nb 20
  have nb21 := nb 21
  have nb26 := nb 26
  have hard : a 10 = 1 ∧ b 10 = 0 ∧ a 9 = 0 ∧ b 9 = 0 := by
    clear * - az bz a17 b17 a4 b4 t10 na9 nb9
    omega
  have one : a 8 = a 7 ∧ b 8 = b 7 ∧ a 7 + b 7 = 1 := by
    clear * - hard a3 b3 t8 u7
    omega
  have base : a 5 = 1 - a 7 ∧ b 4 = a 7 ∧ a 4 = 0 ∧ b 5 = 0 := by
    clear * - a0 a1 a2 b0 b1 b2 na3 na4 nb5 nb6 a16 a18 b16 b18 one
    omega
  have two : a 12 = 0 ∧ a 14 = 2 - a 7 ∧ b 14 = b 12 := by
    clear * - base a6 a7 b6 b7 hard na12 h13
    omega
  have split : a 7 = 0 ∨ a 7 = 1 := by
    clear * - one na7 nb7
    omega
  have none : b 12 = 0 := by
    clear * - split one b5 two t14 nb11 nb12
    omega
  have fork : a 21 = 0 ∧ b 21 = 0 ∧ a 26 = 0 ∧ b 26 = 0 ∧ a 22 = a 7 := by
    clear * - none two one a5 b5 a12 b12 t22 na21 nb21 na26 nb26
    omega
  have cross : a 19 = a 20 ∧ b 19 = b 20 ∧ a 19 + b 19 = 1 := by
    clear * - fork t20 u19 a11 b11
    omega
  have noLight : b 25 = 0 ∧ b 18 = 0 := by
    have p := nb 16
    have q := nb 17
    clear * - two none b8 b9 b15 fork p q nb18
    omega
  have last : a 25 = a 17 + a 18 ∧ b 25 = b 17 + b 18 := by
    clear * - a15 b15 fork a9 b9
    omega
  rcases split with h|h
  · have l : a 25 = 1 ∧ a 20 = 1 := by
      clear * - h noLight cross base a10 b10 h15 a9 last na17 nb18 nb20
      omega
    clear * - h l two a8 a13 h23
    omega
  clear * - h last noLight cross a10 b10 base h24 a14 fork u25 nb18 na18 na20
  omega

theorem forced {q : ℤ} (hq : 5 ≤ q) (p : Plan)
    (ok : ∀ e, |load q p e - x q e| ≤ 3*q) : load q p 27 = 3*q := by
  let a := fun e => (p 0).flow e + (p 1).flow e
  let b := (p 2).flow
  have na (e) : 0 ≤ a e := add_nonneg ((p 0).flow_nonneg e) ((p 1).flow_nonneg e)
  have nb (e) : 0 ≤ b e := (p 2).flow_nonneg e
  have ah : balance a 1 1 0 := by
    intro z
    rw [← net_eq]
    have t : div u v a z = div u v (p 0).flow z + div u v (p 1).flow z := by
      simp only [div,a,sum_add_distrib]
      ring
    rw [t,DirectedPath.div_flow,DirectedPath.div_flow]
    simp [endpointBalance,target]
    rfl
  have bh : balance b 0 0 1 := by
    intro z
    rw [← net_eq]
    unfold b
    rw [DirectedPath.div_flow]
    simp [endpointBalance,target]
  have ca : 0 - (a 1 + a 27) = -1 := ah 17
  have cb : 0 - (b 1 + b 27) = 0 := bh 17
  have bz : b 27 = 0 := by have := nb 1; have := nb 27; omega
  have cut (e : E) :
      (3*q < x q e → 1 ≤ a e + b e) ∧ (x q e < 3*q → a e ≤ 1) ∧
      (x q e < 2*q+2 → a e + b e ≤ 1) ∧ (x q e < 5*q+2 → a e + b e ≤ 2) := by
    have h := abs_le.mp (ok e)
    unfold a b
    unfold load at h
    rcases (p 0).flow_eq_zero_or_one e with d|d <;>
      rcases (p 1).flow_eq_zero_or_one e with f|f <;>
      rcases (p 2).flow_eq_zero_or_one e with g|g <;>
      simp only [d,f,g,mul_one,mul_zero] at h ⊢ <;> omega
  have az : a 27 ≠ 0 := by
    intro hz
    exact bottleneck a b ah bh na nb hz bz
      ((cut 7).1 (by simp [x]))
      ((cut 19).1 (by simp [x]))
      ((cut 25).1 (by simp [x]))
      ((cut 13).2.1 (by simp [x]))
      ((cut 15).2.1 (by simp [x]))
      ((cut 23).2.1 (by simp [x]))
      ((cut 24).2.1 (by simp [x]))
      ((cut 8).2.2.1 (by simp [x]; omega))
      ((cut 10).2.2.1 (by simp [x]))
      ((cut 20).2.2.1 (by simp [x]))
      ((cut 22).2.2.1 (by simp [x]))
      ((cut 14).2.2.2 (by simp [x]; omega))
  have ha : a 27 = 1 := by have := na 1; have := na 27; omega
  change 3*q*(p 0).flow 27 + 3*q*(p 1).flow 27 + (2*q+2)*b 27 = 3*q
  rw [← mul_add,show (p 0).flow 27 + (p 1).flow 27 = 1 from ha,bz]
  ring

theorem either_price_or_error {q : ℤ} (hq : 5 ≤ q) (p : Plan) :
    cost price (routingLoad u v (demand q) p) = 3*(q:ℝ) ∨
    ∃ e, 3*(q:ℝ)+1 ≤ |routingLoad u v (demand q) p e - ref q e| := by
  by_cases h : ∀ e, |load q p e - x q e| ≤ 3*q
  · left
    rw [price_eq,cast_load,forced hq p h]
    norm_num
  push Not at h
  obtain ⟨e,he⟩ := h
  right
  refine ⟨e,?_⟩
  rw [cast_load,ref]
  have hi : 3*q+1 ≤ |load q p e - x q e| := by omega
  exact_mod_cast hi

-- Both witnesses are converted to actual directed paths from their
-- nonnegative unit flows. The switching freedom of all other paths
-- was kept in the lower bound.
def walks (paid : Bool) : Fin 3 → List E :=
  if paid then ![[23,16,14,5,0],[27],[24,22,21,19,18,15,25,14,13,12,8,7,3,2]]
  else ![[23,16,14,5,0],[24,17,15,25,14,13,10,1],[24,22,11,8,7,3,2]]

def use (paid : Bool) (i : Fin 3) (e : E) : ℤ :=
  if e ∈ walks paid i then 1 else 0

theorem realization (paid : Bool) :
    ∃ p : Plan, ∀ i e, (p i).flow e = use paid i e := by
  have check : ∀ c i z, net (use c i) z = endpointBalance 19 (target i) 1 z := by
    decide +kernel
  have each (i : Fin 3) : ∃ t : DirectedPath u v 19 (target i),
      ∀ e, t.flow e = use paid i e := by
    have h : IntegralMultiflow u v 19 (fun _ : Fin 1 => target i)
        (fun _ => 1) (use paid i) := by
      refine ⟨fun _ => by unfold use; split <;> decide,fun z => ?_⟩
      rw [net_eq,check]
      simp [intMultiflowBalance]
    obtain ⟨r,hr⟩ := K3.Eight.units ranked (fun _ => off i) h
    exact ⟨r 0,fun e => by simpa only [Fin.sum_univ_one] using (hr e).symm⟩
  choose t ht using each
  exact ⟨t,ht⟩

theorem paid_control {q : ℤ} (hq : 5 ≤ q) {p : Plan}
    (hp : ∀ i e, (p i).flow e = use true i e) :
    cost price (routingLoad u v (demand q) p) = 3*(q:ℝ) ∧
    ∀ e, |routingLoad u v (demand q) p e - ref q e| < 3*(q:ℝ) := by
  constructor
  · rw [price_eq,cast_load]
    simp +decide [load,hp,use]
  intro e
  rw [cast_load,ref]
  have hh : |load q p e - x q e| < 3*q := by
    unfold load
    simp only [hp, abs_lt]
    fin_cases e <;> simp +decide [use,x] <;> omega
  exact_mod_cast hh

theorem free_control {q : ℤ} (hq : 5 ≤ q) :
    ∃ p : Plan, cost price (routingLoad u v (demand q) p) = 0 ∧
      routingLoad u v (demand q) p 19 - ref q 19 = -(3*(q:ℝ)+1) ∧
      ∀ e, e ≠ 19 → |routingLoad u v (demand q) p e - ref q e| < 3*(q:ℝ) := by
  obtain ⟨p,hp⟩ := realization false
  refine ⟨p,?_,?_,?_⟩
  · rw [price_eq,cast_load]
    simp +decide [load,hp,use]
  · rw [cast_load,ref]
    simp +decide [load,hp,use,x]
  intro e ne
  rw [cast_load,ref]
  have hh : |load q p e - x q e| < 3*q := by
    unfold load
    simp only [hp, abs_lt]
    fin_cases e <;> simp +decide [use,x] at ne ⊢ <;> omega
  exact_mod_cast hh

theorem reference_price (q : ℤ) : cost price (ref q) = 2*(q:ℝ)+4 := by
  rw [price_eq]
  simp [ref,x]

theorem positive_d {q : ℤ} (hq : 5 ≤ q) (i : Fin 3) : 0 < demand q i := by
  apply Int.cast_pos.mpr
  fin_cases i <;> simp [d] <;> omega

theorem sharp {q : ℤ} (hq : 5 ≤ q) :
    C1.Acyclic u v ∧ Function.Injective target ∧ (∀ i, target i ≠ 19) ∧
    (∀ i, 0 < demand q i) ∧ C1.EquationOne u v 19 target (demand q) (ref q) ∧
    (∀ e, 0 < ref q e) ∧ C1.largest (demand q) = 3*(q:ℝ) ∧
    u 27 = 19 ∧ v 27 = target 1 ∧ demand q 1 = 3*(q:ℝ) ∧
    cost price (ref q) = 2*(q:ℝ)+4 ∧
    (∀ p : Plan, cost price (routingLoad u v (demand q) p) = 3*(q:ℝ) ∨
      ∃ e, 3*(q:ℝ)+1 ≤ |routingLoad u v (demand q) p e - ref q e|) ∧
    (∃ p : Plan, cost price (routingLoad u v (demand q) p) = 3*(q:ℝ) ∧
      ∀ e, |routingLoad u v (demand q) p e - ref q e| < 3*(q:ℝ)) ∧
    (∃ p : Plan, cost price (routingLoad u v (demand q) p) = 0 ∧
      routingLoad u v (demand q) p 19 - ref q 19 = -(3*(q:ℝ)+1) ∧
      ∀ e, e ≠ 19 → |routingLoad u v (demand q) p e - ref q e| < 3*(q:ℝ)) := by
  obtain ⟨p,hp⟩ := realization true
  exact ⟨(C1.ranked_iff_acyclic _ _).mp ranked,distinct,off,positive_d hq,input hq,
    fun e => Int.cast_pos.mpr (positive hq e),largest hq,rfl,rfl,by simp [demand,d],
    reference_price q,either_price_or_error hq,⟨p,paid_control hq hp⟩,free_control hq⟩

-- Any smaller factor fails on some member, even though strict accuracy
-- can be attained if the cost constraint is dropped.
theorem large_index {r : ℝ} (hr : r < 3/2) :
    ∃ q : ℤ, 5 ≤ q ∧ r * (2*(q:ℝ)+4+1/4) < 3*(q:ℝ) := by
  obtain ⟨q,h⟩ := exists_int_gt (max 5 (r*(4+1/4) / (3-2*r)))
  have h1 : (5:ℝ) < (q:ℝ) := lt_of_le_of_lt (le_max_left _ _) h
  have h2 := (div_lt_iff₀ (show 0 < 3-2*r by linarith)).mp
    (lt_of_le_of_lt (le_max_right _ _) h)
  exact ⟨q,by exact_mod_cast h1.le,by linarith⟩

theorem below {r : ℝ} (hr : r < 3/2) :
    ∃ q : ℤ, 5 ≤ q ∧
      ∀ p : Plan, (∀ e, |routingLoad u v (demand q) p e - ref q e| ≤
          C1.largest (demand q)) →
        r * cost price (ref q) < cost price (routingLoad u v (demand q) p) := by
  obtain ⟨q,hq,h⟩ := large_index (r:=max r 0) (by exact max_lt hr (by norm_num))
  refine ⟨q,hq,?_⟩
  intro p good
  rw [largest hq] at good
  rcases either_price_or_error hq p with c|⟨e,he⟩
  · rw [reference_price,c]
    have hq' : (5:ℝ) ≤ q := by exact_mod_cast hq
    exact lt_of_le_of_lt (mul_le_mul (le_max_left r 0)
      (by linarith) (by linarith) (le_max_right _ _)) h
  linarith [good e]

-- Break the tie in either direction by adding 1/4 on the selected
-- heavy path of the paid witness.
noncomputable def raised (q : ℤ) (i j : Fin 3) : ℝ :=
  demand q j + if j = i then 1/4 else 0

noncomputable def shifted (q : ℤ) (i : Fin 3) (e : E) : ℝ :=
  ref q e + 1/4 * (use true i e : ℝ)

theorem increase (q : ℤ) (i : Fin 3) (p : Plan) (e : E) :
    routingLoad u v (raised q i) p e = routingLoad u v (demand q) p e +
      1/4 * ((p i).flow e : ℝ) := by
  simp [routingLoad,raised,add_mul,sum_add_distrib,ite_mul]

theorem shifted_pos {q : ℤ} (hq : 5 ≤ q) (i : Fin 3) (e : E) : 0 < shifted q i e := by
  have h : 0 < ref q e := Int.cast_pos.mpr (positive hq e)
  unfold shifted use
  split <;> norm_num <;> linarith

theorem shifted_input {q : ℤ} (hq : 5 ≤ q) (i : Fin 3) :
    C1.EquationOne u v 19 target (raised q i) (shifted q i) := by
  rw [C1.equationOne_iff distinct off]
  obtain ⟨p,hp⟩ := realization true
  have hre := (C1.equationOne_iff distinct off).mp (input hq)
  refine ⟨fun a => (shifted_pos hq i a).le,fun z => ?_⟩
  have eq : div u v (shifted q i) z = div u v (ref q) z +
      div u v (fun a => 1/4*((p i).flow a : ℝ)) z := by
    simp only [div,shifted,hp,sum_add_distrib]
    ring
  rw [eq,hre.2,DirectedPath.real_div_smul]
  unfold multiflowBalance
  calc
    _ = ∑ j, (realEndpointBalance 19 (target j) (demand q j) z +
            if j = i then realEndpointBalance 19 (target i) (1/4) z else 0) := by
      simp [sum_add_distrib]
    _ = _ := by
      refine sum_congr rfl fun j _ => ?_
      by_cases h : j = i
      · subst j
        simp [raised,realEndpointBalance]
        split_ifs <;> ring
      simp [raised,h]

theorem price_only (w : Fin 3 → ℝ) (p : Plan) :
    cost price (routingLoad u v w p) = w 1 * ((p 1).flow 27 : ℝ) := by
  have zero (i : Fin 3) (hi : i ≠ 1) : (p i).flow 27 = 0 := by
    have t := DirectedPath.div_flow _ _ (p i) 17
    rw [net_eq] at t
    have he : (17:V) ≠ target i := by fin_cases i <;> simp +decide at hi ⊢
    have e : 0 - ((p i).flow 1 + (p i).flow 27) = 0 := by
      rw [endpointBalance,if_neg he] at t
      exact t
    have := (p i).flow_nonneg 1
    have := (p i).flow_nonneg 27
    omega
  rw [price_eq]
  simp [routingLoad,Fin.sum_univ_three,zero 0 (by decide),zero 2 (by decide)]

theorem shifted_charge {q : ℤ} (hq : 5 ≤ q) (i : Fin 3) (p : Plan)
    (h : ∀ e, |routingLoad u v (raised q i) p e - shifted q i e| ≤ 3*(q:ℝ)+1/4) :
    cost price (routingLoad u v (raised q i) p) = raised q i 1 := by
  have paid : cost price (routingLoad u v (demand q) p) = 3*(q:ℝ) := by
    rcases either_price_or_error hq p with a|⟨e,f⟩
    · exact a
    specialize h e
    rw [increase,shifted,abs_le] at h
    have le : |routingLoad u v (demand q) p e - ref q e| < 3*(q:ℝ)+1 := by
      rw [abs_lt]
      unfold use at h
      rcases (p i).flow_eq_zero_or_one e with g|g <;>
        rw [g] at h <;> split at h <;> norm_num at h <;> constructor <;> linarith
    exact (f.not_gt le).elim
  rw [price_only] at paid ⊢
  rcases (p 1).flow_eq_zero_or_one 27 with g|g
  · rw [g,Int.cast_zero,mul_zero] at paid
    have : (5:ℝ) ≤ q := by exact_mod_cast hq
    linarith
  rw [g,Int.cast_one,mul_one]

theorem size {q : ℤ} (hq : 5 ≤ q) {i : Fin 3} (hi : i ≠ 2) :
    Function.Injective (raised q i) ∧ (∀ j, 0 < raised q i j) ∧
    (∀ j, j ≠ i → raised q i j < raised q i i) ∧
    C1.largest (raised q i) = 3*(q:ℝ)+1/4 := by
  have h : (5:ℝ) ≤ q := by exact_mod_cast hq
  have top : raised q i i = 3*(q:ℝ)+1/4 := by
    fin_cases i <;> simp +decide [raised,demand,d] at hi ⊢
  have less : ∀ j, j ≠ i → raised q i j < raised q i i := by
    intro j ne
    rw [top]
    simp [raised,ne]
    fin_cases j <;> norm_num [demand,d]
    linarith
  refine ⟨?_,?_,less,?_⟩
  · intro j k eq
    fin_cases i <;> simp +decide at hi
    all_goals
      fin_cases j <;> fin_cases k <;> first | rfl | (norm_num [raised,demand,d] at eq <;> linarith)
  · intro j
    have hh := positive_d hq j
    unfold raised
    split <;> linarith
  rw [← top]
  refine le_antisymm (sup'_le _ _ (fun j _ => ?_)) (le_sup' _ (mem_univ _))
  by_cases e : j = i
  · exact le_of_eq (congrArg _ e)
  exact (less _ e).le

theorem perturb {q : ℤ} (hq : 5 ≤ q) {i : Fin 3} (hi : i ≠ 2) :
    C1.EquationOne u v 19 target (raised q i) (shifted q i) ∧
    (∀ e, 0 < shifted q i e) ∧ Function.Injective (raised q i) ∧
    (∀ j, 0 < raised q i j) ∧ (∀ j, j ≠ i → raised q i j < raised q i i) ∧
    C1.largest (raised q i) = 3*(q:ℝ)+1/4 ∧
    cost price (shifted q i) = 2*(q:ℝ)+4 + (if i = 1 then 1/4 else 0) ∧
    raised q i 1 = 3*(q:ℝ) + (if i = 1 then 1/4 else 0) ∧
    (∀ p : Plan, (∀ e, |routingLoad u v (raised q i) p e - shifted q i e| ≤
      C1.largest (raised q i)) → cost price (routingLoad u v (raised q i) p) = raised q i 1) ∧
    ∃ p : Plan, ∀ e, |routingLoad u v (raised q i) p e - shifted q i e| <
      C1.largest (raised q i) := by
  obtain ⟨inj,pos,top,m⟩ := size hq hi
  refine ⟨shifted_input hq i,shifted_pos hq i,inj,pos,top,m,?_,?_,?_,?_⟩
  · rw [price_eq]
    fin_cases i <;> simp +decide [shifted,ref,x,use]
  · simp [raised,demand,d,eq_comm]
  · intro p h
    rw [m] at h
    exact shifted_charge hq i p h
  obtain ⟨p,hp⟩ := realization true
  refine ⟨p,fun e => ?_⟩
  rw [m,increase,shifted,hp,add_sub_add_right_eq_sub]
  linarith [(paid_control hq hp).2 e]

theorem distinct_below {r : ℝ} (hr : r < 3/2) :
    ∃ q : ℤ, 5 ≤ q ∧ ∀ i : Fin 3, i ≠ 2 →
      ∀ p : Plan, (∀ e, |routingLoad u v (raised q i) p e - shifted q i e| ≤
          C1.largest (raised q i)) →
        r * cost price (shifted q i) < cost price (routingLoad u v (raised q i) p) := by
  obtain ⟨q,hq,h⟩ := large_index (r:=max r 0) (by exact max_lt hr (by norm_num))
  refine ⟨q,hq,?_⟩
  intro i hi p good
  obtain ⟨_,_,_,_,_,_,c,d,f,_⟩ := perturb hq hi
  rw [c,f p good,d]
  have hq' : (5:ℝ) ≤ q := by exact_mod_cast hq
  have bound : 0 ≤ (if i = 1 then (1:ℝ)/4 else 0) ∧
      (if i = 1 then (1:ℝ)/4 else 0) ≤ 1/4 := by split <;> norm_num
  refine lt_of_lt_of_le ?_ (le_add_of_nonneg_right bound.1)
  exact lt_of_le_of_lt (mul_le_mul (le_max_left r 0)
      (by linarith [bound.2]) (by linarith [bound.1]) (le_max_right _ _)) h

end Msverify.DirectHeavy

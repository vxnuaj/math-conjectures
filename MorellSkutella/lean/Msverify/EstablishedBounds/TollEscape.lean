/- A one-unit relaxation of a single lower bound opens the early exit. -/
import Msverify.EstablishedBounds.TollChain

namespace Msverify.Toll
open Finset

def exitPlan : Fin 3 → List Wire := ![
  [1,6,12,14,22,24,32,34,46,48,54,55,57,58,60,63,71,73],
  [0,4,21,22,23,25,27,29,30,32,33,35,38,47,50,64,65,67,72,73],
  [1,5,8,15,16,18,20,39,40,41,43,44,51,53,68,70]]
def alt (i : Fin 3) (e : Wire) : ℤ := if e ∈ exitPlan i then 1 else 0
theorem alt_bits : bit alt := by unfold bit; decide +kernel

theorem alt_flow (i : Fin 3) (z : Place) :
    div u v (alt i) z = endpointBalance 0 (if i = 2 then 47 else 49) 1 z := by
  rw [net_eq]
  exact (by decide +kernel :
    ∀ i z, net (alt i) z = endpointBalance 0 (if i = 2 then 47 else 49) 1 z) i z

theorem miss (n : ℕ) :
    amount n alt 9 - x 0 n 9 = -(50+(n:ℤ)) := by
  rw [← zero_add n,expand,zero_add,x]
  rw [show amount 0 alt 9 = 0 by decide +kernel,show number alt 9 = 0 by decide +kernel,
    show base 9 = 50 by decide,show prior 9 = 1 by decide]
  ring

theorem other (n : ℕ) (a : Wire) (ne : a ≠ 9) :
    |amount n alt a - x 0 n a| < 49 + (n:ℤ) := by
  have test : ∀ a : Wire, a ≠ 9 →
      |amount 0 alt a - base a| < 49 ∧ |number alt a - prior a| ≤ 1 := by
    decide +kernel
  obtain ⟨h,g⟩ := test a ne
  rw [← zero_add n,expand,zero_add,x,abs_lt]
  rw [abs_lt] at h
  rw [abs_le] at g
  have hn : 0 ≤ (n:ℤ) := by omega
  push_cast
  constructor <;> nlinarith

namespace Circuit
variable {V A : Type} [Fintype A] [DecidableEq V] {C : Circuit V A} {k j : ℕ}

def Escape (C : Circuit V A) (n : ℕ) : Prop :=
  ∃ (p : Fin 3 → A → ℤ) (bad : A), bit p ∧
    (∀ i z, div C.tail C.head (p i) z = endpointBalance C.src (C.goal i) 1 z) ∧
    amount n p bad - C.ref bad = -(50+(n:ℤ)) ∧
    ∀ e, e ≠ bad → |amount n p e - C.ref e| < 49 + (n:ℤ)

def once (i : Fin 3) : Bigger Unit → ℤ
  | .inl e => alt i e
  | .inr (.inl _) => if i = 2 then 0 else 1
  | .inr (.inr e) => if e = (if i = 2 then 0 else 2) then 1 else 0

theorem one (n : ℕ) : ((trivial n).next 0 n).Escape n := by
  refine ⟨once,localArc 9,?_,?_,miss n,?_⟩
  · intro i
    rintro (e|e|m)
    · exact alt_bits i e
    · simp [once]; tauto
    simp [once]; tauto
  · intro i z
    cases z with
    | inl z =>
      rw [left]
      change div u v (alt i) z + _ + _ + _ = _
      rw [alt_flow]
      fin_cases i <;> simp +decide [once,goal,next,endpointBalance]
    | inr z =>
      rw [right]
      fin_cases i <;> fin_cases z <;>
        simp +decide [once,rest,goal,next,trivial,div,endpointBalance]
  rintro (e|e|m) ne
  · exact other n e (fun h => ne (congrArg localArc h))
  · simp +decide [amount,w,Fin.sum_univ_three,once,next,trivial,abs_lt]
    omega
  fin_cases m <;> simp +decide [amount,w,Fin.sum_univ_three,once,next,abs_lt] <;> omega

theorem prepend (he : C.Escape (k+j)) : (C.next k j).Escape (k+j) := by
  obtain ⟨p,e,hb,hf,h1,h2⟩ := he
  refine ⟨extend p,rest e,?_,?_,h1,?_⟩
  · intro i
    rintro (a|a|l)
    · exact bits i a
    · exact hb i a
    simp [extend]; tauto
  · intro i z
    have hg : (C.next k j).goal i = .inr (C.goal i) := by
      by_cases h : i = 2 <;> simp [goal,next,h]
    rw [hg]
    cases z with
    | inl z =>
      rw [left]
      change div u v (witness i) z + _ + _ + _ = _
      rw [witness_flow]
      simp +decide [extend,next,endpointBalance]
    | inr z =>
      rw [right]
      change div C.tail C.head (p i) z - _ - _ = _
      rw [hf]
      simp +decide [extend,next,endpointBalance]
  rintro (a|a|m) ne
  · exact witness_strict k j a
  · exact h2 a (fun h => ne (congrArg rest h))
  fin_cases m <;> simp +decide [amount,w,Fin.sum_univ_three,extend,next,abs_lt] <;> omega

theorem escape_chain (n k : ℕ) (le : k ≤ n) :
    ∃ (V A : Type) (_fv : Fintype V) (_fa : Fintype A) (_ev : DecidableEq V) (_ea : DecidableEq A),
      ∃ C : Circuit V A, C.Works n (k+1) ∧ C.Escape n := by
  induction k with
  | zero =>
    have h := extend_ok (C:=trivial n) (k:=0) (j:=n) (by rw [zero_add]; exact zero n)
    rw [zero_add] at h
    exact ⟨Place ⊕ Fin 3,Bigger Unit,inferInstance,inferInstance,
      inferInstance,inferInstance,_,h,one n⟩
  | succ k ih =>
    obtain ⟨V,A,fv,fa,ev,ea,C,ok,esc⟩ := ih (by omega)
    have eq : k+1 + (n-(k+1)) = n := by omega
    have h := extend_ok (k:=k+1) (j:=n-(k+1)) (C:=C) (by rw [eq]; exact ok)
    have h1 := prepend (k:=k+1) (j:=n-(k+1)) (C:=C) (by rw [eq]; exact esc)
    rw [eq] at h h1
    exact ⟨Place ⊕ V,Bigger A,inferInstance,inferInstance,inferInstance,inferInstance,_,h,h1⟩

end Circuit
end Msverify.Toll

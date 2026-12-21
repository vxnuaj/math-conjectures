/- Two independent circuits and a fork recombining their residuals. -/
import Msverify.EstablishedBounds.TollChain
import Msverify.Counterexample.Threshold

namespace Msverify.Four

open Toll Toll.Circuit Finset

variable {V W A B : Type} (P : Circuit V A) (Q : Circuit W B)

abbrev Node (V W : Type) := V ⊕ W ⊕ Fin 6
abbrev Arc (A B : Type) := A ⊕ B ⊕ Fin 11
abbrev leftArc (a : A) : Arc A B := .inl a
abbrev rightArc (a : B) : Arc A B := .inr (.inl a)
abbrev gate (i : Fin 11) : Arc A B := .inr (.inr i)
abbrev aux (i : Fin 6) : Node V W := .inr (.inr i)
abbrev source : Node V W := aux 0
def target : Fin 4 → Node V W := ![aux 4,aux 5,.inl P.early,.inr (.inl Q.early)]
def d : Fin 4 → ℤ := ![780,780,648,769]
noncomputable def demand (i : Fin 4) : ℝ := d i

def tail : Arc A B → Node V W
  | .inl a => .inl (P.tail a)
  | .inr (.inl a) => .inr (.inl (Q.tail a))
  | .inr (.inr i) => ![aux 0,aux 0,.inl P.last,.inl P.last,aux 1,.inr (.inl Q.last),
      .inr (.inl Q.last),.inr (.inl Q.last),aux 2,aux 3,aux 3] i

def head : Arc A B → Node V W
  | .inl a => .inl (P.head a)
  | .inr (.inl a) => .inr (.inl (Q.head a))
  | .inr (.inr i) => ![.inl P.src,aux 1,aux 1,aux 2,.inr (.inl Q.src),aux 2,
      aux 4,aux 5,aux 3,.inl P.early,.inr (.inl Q.early)] i

def gateMass : Fin 11 → ℤ := ![2196,781,1415,589,2196,37,780,780,626,456,170]
def ref : Arc A B → ℤ
  | .inl a => 12 * P.ref a
  | .inr (.inl a) => Q.ref a
  | .inr (.inr i) => gateMass i

noncomputable def x (a : Arc A B) : ℝ := ref P Q a

theorem distinct : Function.Injective (target P Q) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp +decide [target,aux] at h ⊢
theorem off (i) : target P Q i ≠ source := by
  fin_cases i <;> simp +decide [target,aux,source]

variable [DecidableEq V] [DecidableEq W] [Fintype A] [Fintype B]
  (ok : P.Works 16 16) (good : Q.Works 731 599)

def order (r : V → ℕ) (s : W → ℕ) (a b : ℕ) : Node V W → ℕ
  | .inl z => if z = P.early then a+b+7 else 1+r z
  | .inr (.inl z) => if z = Q.early then a+b+7 else a+3+s z
  | .inr (.inr i) => ![0,a+2,a+b+4,a+b+5,a+b+6,a+b+6] i

include ok good in
theorem ranked [Fintype V] [Fintype W] : IsRankedDAG (tail P Q) (head P Q) := by
  obtain ⟨r,hr⟩ := ok.ranked
  obtain ⟨s,hs⟩ := good.ranked
  let a := univ.sup r
  let b := univ.sup s
  have lr (z) : r z ≤ a := le_sup (mem_univ z)
  have ls (z) : s z ≤ b := le_sup (mem_univ z)
  refine ⟨order P Q r s a b,?_⟩
  rintro (e|e|i)
  · simp [order,tail,head,ok.stop]
    have := hr e
    have := lr (P.tail e)
    split <;> omega
  · simp [order,tail,head,good.stop]
    have := hs e
    have := ls (Q.tail e)
    split <;> omega
  have := lr P.last
  have := ls Q.last
  fin_cases i <;> simp [tail,head,aux,order,ok.sep.1,good.sep.1,ok.sep.2.2.symm,
    good.sep.2.2.symm] <;> omega

variable (y : Arc A B → ℤ)

set_option maxHeartbeats 1000000
theorem left_net (z : V) :
    div (tail P Q) (head P Q) y (.inl z) =
      div P.tail P.head (fun e => y (leftArc e)) z +
      (if z = P.last then y (gate 2) + y (gate 3) else 0) -
      (if z = P.src then y (gate 0) else 0) - (if z = P.early then y (gate 9) else 0) := by
  simp [div,sum_filter,Fintype.sum_sum_type,Fin.sum_univ_succ,tail,head,
    leftArc,aux,gate,@eq_comm V P.last z,@eq_comm V P.src z,@eq_comm V P.early z]
  split_ifs <;> abel

theorem right_net (z : W) :
    div (tail P Q) (head P Q) y (.inr (.inl z)) =
      div Q.tail Q.head (fun e => y (rightArc e)) z +
      (if z = Q.last then y (gate 5) + y (gate 6) + y (gate 7) else 0) -
      (if z = Q.src then y (gate 4) else 0) - (if z = Q.early then y (gate 10) else 0) := by
  simp [div,sum_filter,Fintype.sum_sum_type,Fin.sum_univ_succ,tail,head,
    rightArc,aux,gate,@eq_comm W Q.last z,@eq_comm W Q.src z,@eq_comm W Q.early z]
  split_ifs <;> abel

def macroNet (z : Fin 6) := ![
  y (gate 0)+y (gate 1), y (gate 4)-y (gate 1)-y (gate 2),
  y (gate 8)-y (gate 3)-y (gate 5), y (gate 9)+y (gate 10)-y (gate 8),
  -y (gate 6),-y (gate 7)] z

theorem aux_net (z : Fin 6) :
    div (tail P Q) (head P Q) y (aux z) = macroNet y z := by
  simp [div,sum_filter,Fintype.sum_sum_type,Fin.sum_univ_succ,tail,head,aux]
  fin_cases z <;> simp +decide [macroNet,gate] <;> abel

end Msverify.Four

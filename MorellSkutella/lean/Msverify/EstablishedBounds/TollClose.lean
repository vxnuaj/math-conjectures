/- Complete the continuing outlet into two heavy destinations and one priced arc. -/
import Msverify.EstablishedBounds.TollEscape

namespace Msverify.Toll.Close

open Finset Circuit EstablishedBounds

variable {V A : Type} (C : Circuit V A) (n : ℕ)

abbrev Node (V : Type) := V ⊕ Unit
abbrev Arc (A : Type) := A ⊕ Fin 2
abbrev endArc (i : Fin 2) : Arc A := .inr i

def target : Fin 3 → Node V := ![.inr (),.inl C.last,.inl C.early]
def tail : Arc A → Node V
  | .inl e => .inl (C.tail e)
  | .inr _ => .inl C.last
def head : Arc A → Node V
  | .inl e => .inl (C.head e)
  | .inr i => if i = 0 then .inr () else .inl C.early
def ref : Arc A → ℤ
  | .inl e => C.ref e
  | .inr i => if i = 0 then 49+n else 37
noncomputable def x (e : Arc A) : ℝ := ref C n e
noncomputable def demand (i : Fin 3) : ℝ := w n i

variable [Fintype A] [DecidableEq V]
  (ok : C.Works n (n+1))
include ok in
theorem ranked [Fintype V] : IsRankedDAG (tail C) (head C) := by
  obtain ⟨r,h⟩ := ok.ranked
  let m := univ.sup r + 1
  have hm (z) : r z < m := Nat.lt_succ_of_le (le_sup (mem_univ z))
  refine ⟨Sum.elim (fun z => if z = C.early then m else r z) (fun _ => m),?_⟩
  rintro (e|i)
  · simp [tail,head,ok.stop]
    split
    · exact hm _
    exact h e
  fin_cases i <;> simp +decide [tail,head,ok.sep.2.2.symm,hm]

include ok in
theorem distinct : Function.Injective (target C) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp +decide [target,ok.sep.2.2,ok.sep.2.2.symm] at h ⊢

include ok in
theorem off (i) : target C i ≠ .inl C.src := by
  fin_cases i <;> simp [target,ok.sep.1.symm,ok.sep.2.1.symm]

include ok in
theorem positive (a : Arc A) : 0 < ref C n a := by
  rcases a with a|i
  · exact ok.positive a
  simp [ref]; split <;> omega

variable (y : Arc A → ℤ)

theorem old (z : V) :
    div (tail C) (head C) y (.inl z) =
      div C.tail C.head (fun e => y (.inl e)) z +
      (if z = C.last then y (endArc 0) + y (endArc 1) else 0) -
      (if z = C.early then y (endArc 1) else 0) := by
  simp +decide [div,sum_filter,Fintype.sum_sum_type,Fin.sum_univ_two,tail,head,endArc,
    @eq_comm V C.last z,@eq_comm V C.early z]
  split_ifs <;> abel

theorem leaf :
    div (tail C) (head C) y (.inr ()) = -y (endArc 0) := by
  simp +decide [div,sum_filter,Fintype.sum_sum_type,tail,head,endArc]

include ok in
theorem equation :
    C1.EquationOne (tail C) (head C) (.inl C.src) (target C) (demand n) (x C n) := by
  rw [C1.equationOne_iff (distinct C n ok) (off C n ok)]
  refine ⟨fun a => (Int.cast_pos.mpr (positive C n ok a)).le,fun z => ?_⟩
  have law : div (tail C) (head C) (ref C n) z =
      intMultiflowBalance (.inl C.src) (target C) (w n) z := by
    rcases z with z|⟨⟩
    · rw [old]
      change div C.tail C.head C.ref z + _ - _ = _
      rw [ok.input]
      simp +decide [netAt,intMultiflowBalance,endpointBalance,target,Fin.sum_univ_three,
        w,ref]
      split_ifs <;> omega
    rw [leaf]
    simp +decide [intMultiflowBalance,endpointBalance,target,Fin.sum_univ_three,w,ref]
  have hh := congrArg (Int.cast : ℤ → ℝ) law
  simpa [div,x,demand,multiflowBalance,intMultiflowBalance,realEndpointBalance,
    endpointBalance] using hh

omit [Fintype A] [DecidableEq V] in
theorem maximum : C1.largest (demand n) = 49 + (n:ℝ) := by
  apply le_antisymm
  · refine Finset.sup'_le _ _ (fun i _ => ?_)
    fin_cases i <;> simp +decide [demand,w]
    linarith
  rw [show 49 + (n:ℝ) = demand n 0 by simp +decide [demand,w]]
  exact Finset.le_sup' _ (Finset.mem_univ _)

abbrev Routes := Routing (tail C) (head C) (.inl C.src) (target C)
variable [DecidableEq A]
def price (a : Arc A) : ℝ := if a = endArc 1 then 1 else 0
theorem paid (f : Arc A → ℝ) : cost price f = f (endArc 1) := by simp [cost,price]
noncomputable def Y (p : Routes C) := routingLoad (tail C) (head C) (demand n) p

omit [Fintype A] [DecidableEq V] in
theorem expand (p : Routes C) (a) :
    Y C n p a = (amount n (fun i => (p i).flow) a : ℝ) := by
  simp [Y,amount,demand,routingLoad]

end Msverify.Toll.Close

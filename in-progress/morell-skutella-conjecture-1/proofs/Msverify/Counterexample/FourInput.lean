import Msverify.Counterexample.FourGraph
namespace Msverify.Four

open Toll Toll.Circuit Finset

variable {V W A B : Type} (P : Circuit V A) (Q : Circuit W B)
variable [DecidableEq V] [DecidableEq W] [Fintype A] [Fintype B]
  (ok : P.Works 16 16) (good : Q.Works 731 599)


set_option maxHeartbeats 1000000

include ok good in
theorem supply (z : Node V W) :
    div (tail P Q) (head P Q) (ref P Q) z = intMultiflowBalance source (target P Q) d z := by
  rcases z with z|z|z
  · rw [left_net]
    have he : div P.tail P.head (fun e => ref P Q (leftArc e)) z =
        12 * div P.tail P.head P.ref z := by
      simp [div,ref,mul_sub,Finset.mul_sum]
    rw [he,ok.input]
    simp [netAt,ref,gateMass,intMultiflowBalance,Fin.sum_univ_succ,d,
      endpointBalance,target,source,aux]
    split_ifs <;> omega
  · rw [right_net]
    change div Q.tail Q.head Q.ref z + _ - _ - _ = _
    rw [good.input]
    simp [netAt,ref,gateMass,intMultiflowBalance,Fin.sum_univ_succ,d,
      endpointBalance,target,source,aux]
    split_ifs <;> omega
  rw [aux_net]
  fin_cases z <;> simp +decide [intMultiflowBalance,endpointBalance,Fin.sum_univ_succ,d,
    source,target,macroNet,aux,ref,gateMass]

include ok good in
theorem positive (a) : 0 < ref P Q a := by
  rcases a with a|a|a
  · exact mul_pos (by norm_num) (ok.positive a)
  · exact good.positive a
  exact (by decide : ∀ i, 0 < gateMass i) a

include ok good in
theorem equation : C1.EquationOne (tail P Q) (head P Q) source (target P Q) demand (x P Q) := by
  rw [C1.equationOne_iff (distinct P Q) (off P Q)]
  refine ⟨fun a => (Int.cast_pos.mpr (positive P Q ok good a)).le,?_⟩
  intro z
  have h := congrArg (Int.cast : ℤ → ℝ) (supply P Q ok good z)
  simpa [div,x,demand,intMultiflowBalance,multiflowBalance,endpointBalance,
    realEndpointBalance] using h

theorem maximum : C1.largest demand = 780 := by
  apply le_antisymm
  · refine Finset.sup'_le _ _ (fun i _ => ?_)
    fin_cases i <;> norm_num [demand,d]
  rw [show (780:ℝ) = demand 0 by norm_num [demand,d]]
  exact Finset.le_sup' demand (Finset.mem_univ _)

abbrev Routes := Routing (tail P Q) (head P Q) source (target P Q)

variable {P Q} [DecidableEq A] [DecidableEq B]
def g (p : Routes P Q) (i : Fin 4) (a : Fin 11) := (p i).flow (gate a)
def l (p : Routes P Q) (i : Fin 4) (e : A) := (p i).flow (leftArc e)
def r (p : Routes P Q) (i : Fin 4) (e : B) := (p i).flow (rightArc e)

def val (z : Fin 4 → ℤ) := 780 * z 0 + 780 * z 1 + 648 * z 2 + 769 * z 3
def load (p : Routes P Q) (e) := val (fun i => (p i).flow e)
def Fine (p : Routes P Q) := ∀ e, |load p e - ref P Q e| ≤ 780

variable (p : Routes P Q)
omit [DecidableEq V] [DecidableEq W] [Fintype A] [Fintype B] in
theorem cast_load (e) : routingLoad (tail P Q) (head P Q) demand p e = load p e := by
  simp [load,val,routingLoad,demand,d,Fin.sum_univ_succ,add_assoc]

omit [DecidableEq V] [DecidableEq W] [Fintype A] [Fintype B] in
theorem fine (h : ∀ e, |routingLoad (tail P Q) (head P Q) demand p e - x P Q e| ≤ 780) :
    Fine p := by
  intro e
  have t := h e
  rw [x,cast_load] at t
  exact_mod_cast t

omit [DecidableEq V] [DecidableEq W] [Fintype A] [Fintype B] in
theorem bits (i a) : g p i a = 0 ∨ g p i a = 1 := (p i).flow_eq_zero_or_one _

theorem left_balance (i : Fin 4) (z : V) :
    div P.tail P.head (l p i) z = P.netAt (g p i 0)
      ((if i = 2 then 1 else 0)-g p i 9) (g p i 2 + g p i 3) z := by
  have h := DirectedPath.div_flow _ _ (p i) (.inl z)
  rw [left_net] at h
  have eq : Sum.inl z = target P Q i ↔ i = 2 ∧ z = P.early := by
    fin_cases i <;> simp +decide [target,aux]
  have hn : Sum.inl z ≠ (source : Node V W) := by simp [source,aux]
  rw [endpointBalance,if_neg hn,if_congr eq rfl rfl] at h
  unfold l g netAt
  split_ifs at * <;> first | omega | tauto

theorem right_balance (i : Fin 4) (z : W) :
    div Q.tail Q.head (r p i) z = Q.netAt (g p i 4)
      ((if i = 3 then 1 else 0)-g p i 10) (g p i 5 + g p i 6 + g p i 7) z := by
  have h := DirectedPath.div_flow _ _ (p i) (.inr (.inl z))
  rw [right_net] at h
  have eq : Sum.inr (Sum.inl z) = target P Q i ↔ i = 3 ∧ z = Q.early := by
    fin_cases i <;> simp +decide [target,aux]
  have hn : Sum.inr (Sum.inl z) ≠ (source : Node V W) := by simp [source,aux]
  rw [endpointBalance,if_neg hn,if_congr eq rfl rfl] at h
  unfold r g netAt
  split_ifs at * <;> first | omega | tauto

end Msverify.Four

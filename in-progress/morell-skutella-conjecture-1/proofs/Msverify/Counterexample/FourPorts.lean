/- Exact endpoint alternatives for each individual path. -/
import Msverify.Counterexample.FourInput
namespace Msverify.Four

open Toll Toll.Circuit Finset

variable {V W A B : Type} (P : Circuit V A) (Q : Circuit W B)
variable [DecidableEq V] [DecidableEq W] [Fintype A] [Fintype B]
  (ok : P.Works 16 16) (good : Q.Works 731 599)

variable [Fintype V] [Fintype W] [DecidableEq A] [DecidableEq B]
variable {P Q} (p : Routes P Q)


def earlyP (i : Fin 4) := (if i = 2 then 1 else 0) - g p i 9
def earlyQ (i : Fin 4) := (if i = 3 then 1 else 0) - g p i 10

omit [Fintype W] in
include ok in
theorem throughP (i : Fin 4) :
    g p i 0 = earlyP p i + l p i P.final ∧ 0 ≤ earlyP p i := by
  have h := ok.total (left_balance p i)
  have h1 := left_balance p i P.last
  rw [ok.endEq] at h1
  simp [netAt,ok.sep.2.1.symm,ok.sep.2.2.symm] at h1
  have h2 := ok.early (l p i) (fun e => (p i).flow_nonneg _)
  rw [left_balance] at h2
  simp [netAt,ok.sep.1.symm,ok.sep.2.2] at h2
  unfold earlyP
  constructor <;> omega

omit [Fintype V] in
include good in
theorem throughQ (i : Fin 4) :
    g p i 4 = earlyQ p i + (g p i 5 + g p i 6 + g p i 7) ∧ 0 ≤ earlyQ p i := by
  have h := good.total (right_balance p i)
  have h2 := good.early (r p i) (fun e => (p i).flow_nonneg _)
  rw [right_balance] at h2
  simp [netAt,good.sep.1.symm,good.sep.2.2] at h2
  unfold earlyQ
  constructor <;> omega

omit [Fintype V] [Fintype W] in
theorem junctions (i : Fin 4) :
    g p i 0 + g p i 1 = 1 ∧ g p i 9 + g p i 10 = g p i 8 ∧
    g p i 6 = (if i = 0 then 1 else 0) ∧ g p i 7 = (if i = 1 then 1 else 0) := by
  have h (z : Fin 6) := DirectedPath.div_flow _ _ (p i) (aux z)
  have e (z : Fin 6) := (aux_net P Q (p i).flow z).symm.trans (h z)
  have a := e 0
  have b := e 3
  have c := e 4
  have d := e 5
  unfold g
  fin_cases i <;> simp +decide [macroNet,endpointBalance,aux,source,target] at a b c d ⊢ <;>
    exact ⟨a,by omega,by omega,by omega⟩

omit [Fintype W] in
include ok in
theorem left_unit (i : Fin 4) :
    ∀ z, div P.tail P.head (l p i) z =
      P.netAt (g p i 0) (earlyP p i) (g p i 0 - earlyP p i) z := by
  have h := ok.total (left_balance p i)
  intro z
  rw [left_balance,show g p i 2 + g p i 3 = g p i 0 - earlyP p i by unfold earlyP; omega]
  rfl

omit [Fintype V] in
include good in
theorem right_unit (i : Fin 4) :
    ∀ z, div Q.tail Q.head (r p i) z =
      Q.netAt (g p i 4) (earlyQ p i) (g p i 4 - earlyQ p i) z := by
  have h := good.total (right_balance p i)
  intro z
  rw [right_balance,show g p i 5 + g p i 6 + g p i 7 = g p i 4 - earlyQ p i by unfold earlyQ; omega]
  rfl

omit [Fintype W] in
include ok in
theorem unusedP (i : Fin 4) (h0 : g p i 0 = 0) : ∀ e, l p i e = 0 := by
  have h1 := throughP ok p i
  have hn : 0 ≤ l p i P.final := (p i).flow_nonneg _
  have he : earlyP p i = 0 := by omega
  have h := nonnegative_zero_div_eq_zero P.tail P.head (flow:=l p i) ok.ranked
    (fun _ => (p i).flow_nonneg _) (by
      intro z; rw [left_unit ok p i z,h0,he]; simp [netAt])
  exact fun e => congrFun h e

omit [Fintype V] in
include good in
theorem unusedQ (i : Fin 4) (h0 : g p i 4 = 0) : ∀ e, r p i e = 0 := by
  have h1 := throughQ good p i
  have ha := bits p i 5
  have hb := bits p i 6
  have hc := bits p i 7
  have he : earlyQ p i = 0 := by omega
  have h := nonnegative_zero_div_eq_zero Q.tail Q.head (flow:=r p i) good.ranked
    (fun _ => (p i).flow_nonneg _) (by
      intro z; rw [right_unit good p i z,h0,he]; simp [netAt])
  exact fun e => congrFun h e

end Msverify.Four

/- At four destinations the weak radius can fail without costs. -/
import Msverify.Counterexample.FourUse
namespace Msverify.Four

open Toll Toll.Circuit Finset

variable {V W A B : Type} (P : Circuit V A) (Q : Circuit W B)
variable [DecidableEq V] [DecidableEq W] [Fintype A] [Fintype B]
  (ok : P.Works 16 16) (good : Q.Works 731 599)

variable [Fintype V] [Fintype W] [DecidableEq A] [DecidableEq B]
variable {P Q} (p : Routes P Q)

open C1

include ok good in
theorem gap : ∃ a, 781 ≤ |routingLoad (tail P Q) (head P Q) demand p a - x P Q a| := by
  by_contra! h
  apply impossible ok good (p:=p)
  intro e
  have h1 := h e
  rw [x,cast_load] at h1
  have h2 : |load p e - ref P Q e| < 781 := by exact_mod_cast h1
  omega

include ok good in
theorem failure : Fails (tail P Q) (head P Q) source (target P Q) demand (x P Q) := by
  intro r
  obtain ⟨a,ha⟩ := gap ok good r
  refine ⟨a,?_⟩
  rw [maximum]
  by_contra! bad
  have le : |routingLoad (tail P Q) (head P Q) demand r a - x P Q a| ≤ 780 :=
    abs_le.mpr ⟨by linarith [bad.1],by linarith [bad.2]⟩
  linarith

theorem four : CounterexampleAt 4 := by
  obtain ⟨V,A,fv,fa,ev,ea,P,ok⟩ := exists_chain 16 16 (by decide)
  obtain ⟨W,B,fw,fb,ew,eb,Q,good⟩ := exists_chain 731 599 (by decide)
  exact ⟨Node V W,Arc A B,inferInstance,inferInstance,inferInstance,inferInstance,
    tail P Q,head P Q,source,target P Q,demand,x P Q,
    (ranked_iff_acyclic _ _).mp (ranked P Q ok good),distinct P Q,off P Q,
    by intro i; fin_cases i <;> norm_num [demand,d],
    equation P Q ok good,failure ok good⟩

theorem bounds : 3 ≤ firstFailure ∧ firstFailure ≤ 4 :=
  ⟨C1.bounds.1,(failure_iff_ge 4).mp four⟩

theorem excludes {n : ℕ} [NeZero n] (hn : 4 ≤ n) : ¬ At n :=
  (counterexampleAt_iff n).mp (four.mono hn)

theorem exact_question : ThreeDemands ↔ firstFailure = 4 :=
  three_iff.trans ⟨fun h => le_antisymm bounds.2 h, fun h => h.ge⟩

end Msverify.Four

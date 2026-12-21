/- Sharpness with only one arc at the exceptional discrepancy. -/
import Msverify.Counterexample.Four
import Msverify.EstablishedBounds.TollEscape
namespace Msverify.Four

open Toll Toll.Circuit Finset

variable {V W A B : Type} (P : Circuit V A) (Q : Circuit W B)
variable [DecidableEq V] [DecidableEq W] [Fintype A] [Fintype B]
  (ok : P.Works 16 16) (good : Q.Works 731 599)


def plans : Fin 4 → List (Fin 11) := ![[0,2,4,6],[0,2,4,7],[0,3,8,9],[1,4]]
def cross (i : Fin 4) (a : Fin 11) : ℤ := if a ∈ plans i then 1 else 0

variable (p : Fin 3 → A → ℤ) (q : Fin 3 → B → ℤ)
def use (i : Fin 4) : Arc A B → ℤ
  | .inl a => ![p 0 a,p 1 a,p 2 a,0] i
  | .inr (.inl a) => ![q 0 a,q 1 a,0,q 2 a] i
  | .inr (.inr a) => cross i a

omit [DecidableEq V] [DecidableEq W] [Fintype A] [Fintype B] in
theorem nonnegative (bp : bit p) (bq : bit q) (i) (a) : 0 ≤ use p q i a := by
  have a1 (i e) : 0 ≤ p i e := by rcases bp i e with h|h <;> omega
  have a2 (i e) : 0 ≤ q i e := by rcases bq i e with h|h <;> omega
  rcases a with a|a|a
  · fin_cases i <;> simp [use,a1]
  · fin_cases i <;> simp [use,a2]
  exact (by decide : ∀ i a, 0 ≤ cross i a) i a

set_option maxHeartbeats 1200000

theorem realization
    (hp : P.live 16 p) (hq : ∀ i z, div Q.tail Q.head (q i) z = endpointBalance Q.src (Q.goal i) 1 z)
    (i : Fin 4) (z : Node V W) :
    div (tail P Q) (head P Q) (use p q i) z = endpointBalance source (target P Q i) 1 z := by
  rcases z with z|z|z
  · rw [left_net]
    have zero : div P.tail P.head (fun _ => (0:ℤ)) z = 0 := by simp [div]
    fin_cases i <;>
      simp +decide [use,hp.2.1,zero,target,cross,endpointBalance,source,aux]
  · rw [right_net]
    have zero : div Q.tail Q.head (fun _ => (0:ℤ)) z = 0 := by simp [div]
    fin_cases i <;>
      simp +decide [use,hq,zero,target,cross,endpointBalance,source,aux,goal]
  rw [aux_net]
  fin_cases i <;> fin_cases z <;>
    simp +decide [macroNet,use,cross,target,source,endpointBalance,aux]

variable [Fintype V] [Fintype W] [DecidableEq A] [DecidableEq B]
include ok good in
theorem to_paths (hp : P.live 16 p) (bq : bit q)
    (hq : ∀ i z, div Q.tail Q.head (q i) z = endpointBalance Q.src (Q.goal i) 1 z) :
    ∃ t : Routes P Q, ∀ i a, (t i).flow a = use p q i a := by
  have each (i : Fin 4) : ∃ t : DirectedPath (tail P Q) (head P Q) source (target P Q i),
      ∀ a, t.flow a = use p q i a := by
    have hi : IntegralMultiflow (tail P Q) (head P Q) source (fun _ : Fin 1 => target P Q i)
        (fun _ => 1) (use p q i) := by
      refine ⟨nonnegative p q hp.1 bq i,fun z => ?_⟩
      simpa [intMultiflowBalance,Fin.sum_univ_one] using realization P Q p q hp hq i z
    obtain ⟨r,hr⟩ := K3.Eight.units (ranked P Q ok good) (fun _ => off P Q i) hi
    exact ⟨r 0,fun a => by simpa only [Fin.sum_univ_one] using (hr a).symm⟩
  choose t ht using each
  exact ⟨t,ht⟩

include ok good in
theorem attain (escape : Q.Escape 731) :
    ∃ t : Routes P Q, ∃ bad, load t bad - ref P Q bad = -781 ∧
      ∀ a, a ≠ bad → |load t a - ref P Q a| < 780 := by
  obtain ⟨p,hp⟩ := ok.realizes
  obtain ⟨q,e,bq,hq,hb,he⟩ := escape
  obtain ⟨t,ht⟩ := to_paths P Q ok good p q hp bq hq
  have r (a) : load t (rightArc a) = amount 731 q a := by
    simp +decide [load,val,amount,w,Fin.sum_univ_three,ht,use]
  refine ⟨t,rightArc e,?_,?_⟩
  · rw [r]
    exact hb
  rintro (a|a|a) ne
  · have le : load t (leftArc a) = 12 * amount 16 p a := by
      simp +decide [load,val,amount,w,Fin.sum_univ_three,ht,use]
      ring
    change |load t (leftArc a) - 12 * P.ref a| < 780
    rw [le,abs_lt]
    have e := abs_lt.mp (hp.2.2 a)
    omega
  · change |load t (rightArc a) - Q.ref a| < 780
    rw [r]
    exact he a (fun h => ne (congrArg rightArc h))
  have test : ∀ b, |val (fun i => cross i b) - gateMass b| < 780 := by decide +kernel
  change |load t (gate a) - gateMass a| < 780
  unfold load
  simp_rw [ht]
  exact test a

open C1
theorem exact_error :
    ∃ (V A : Type) (_fv : Fintype V) (_fa : Fintype A) (_ev : DecidableEq V) (_ea : DecidableEq A)
      (u v : A → V) (s : V) (t : Fin 4 → V) (x : A → ℝ),
      Acyclic u v ∧ Function.Injective t ∧ (∀ i, t i ≠ s) ∧ (∀ i, 0 < demand i) ∧
      EquationOne u v s t demand x ∧ (∀ a, 0 < x a) ∧
      (∀ r : Routing u v s t, ∃ a, 781 ≤ |routingLoad u v demand r a - x a|) ∧
      ∃ r : Routing u v s t, ∃ e, routingLoad u v demand r e - x e = -781 ∧
        ∀ a, a ≠ e → |routingLoad u v demand r a - x a| < 780 := by
  obtain ⟨V,A,fv,fa,ev,ea,P,ok⟩ := exists_chain 16 16 (by decide)
  obtain ⟨W,B,fw,fb,ew,eb,Q,good,esc⟩ := escape_chain 731 598 (by decide)
  obtain ⟨t,e,te,ta⟩ := attain P Q ok good esc
  refine ⟨Node V W,Arc A B,inferInstance,inferInstance,inferInstance,inferInstance,
    tail P Q,head P Q,source,target P Q,x P Q,
    (ranked_iff_acyclic _ _).mp (ranked P Q ok good),distinct P Q,off P Q,
    by intro i; fin_cases i <;> norm_num [demand,d],
    equation P Q ok good,fun a => Int.cast_pos.mpr (positive P Q ok good a),
    gap ok good,t,e,?_,?_⟩
  · rw [cast_load,x]
    exact_mod_cast te
  intro a ne
  rw [cast_load,x]
  exact_mod_cast ta a ne

end Msverify.Four

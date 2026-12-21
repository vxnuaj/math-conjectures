/- Restrict the selected three paths and absorb the 11-unit perturbation. -/
import Msverify.Counterexample.FourTraffic
namespace Msverify.Four

open Toll Toll.Circuit Finset

variable {V W A B : Type} (P : Circuit V A) (Q : Circuit W B)
variable [DecidableEq V] [DecidableEq W] [Fintype A] [Fintype B]
  (ok : P.Works 16 16) (good : Q.Works 731 599)

variable [Fintype V] [Fintype W] [DecidableEq A] [DecidableEq B]
variable {P Q} (p : Routes P Q)

variable {p : Routes P Q}

theorem roundP (a b t : ℤ) (h : |a - 12*b| ≤ 780) (near : |12*t-a| ≤ 11) :
    |t - b| ≤ 65 := by
  rw [abs_le] at h near ⊢
  omega

omit [Fintype W] in
include ok in
theorem noP (h : Fine p) (hl : g p 2 9 = 0) (hs : g p 2 0 = 1)
    (a b : Fin 4) (na : a ≠ 2) (nb : b ≠ 2)
    (ha : g p a 0 = 1) (hb : g p b 0 = 1)
    (near : ∀ e, |12*(65*l p a e + 65*l p b e + 54*l p 2 e) -
      load p (leftArc e)| ≤ 11) : False := by
  let f := ![l p a,l p b,l p 2]
  apply ok.rejects f
  · intro i e
    fin_cases i
    · exact (p a).flow_eq_zero_or_one _
    · exact (p b).flow_eq_zero_or_one _
    exact (p 2).flow_eq_zero_or_one _
  · have e1 := (otherP (p:=p) ok a na).1
    have e2 := (otherP (p:=p) ok b nb).1
    have e3 : earlyP p 2 = 1 := by simp [earlyP,hl]
    intro i z
    fin_cases i <;> simp +decide [f,left_unit ok,ha,hb,hs,e1,e2,e3,netAt,goal,endpointBalance]
  intro e
  have t : |load p (leftArc e) - 12 * P.ref e| ≤ 780 := h (leftArc e)
  have le := roundP _ _ _ t (near e)
  simpa +decide [amount,w,Fin.sum_univ_three,f] using le

omit [Fintype W] in
include ok in
theorem needP (h : Fine p) : g p 2 9 = 1 := by
  by_contra bad
  have hl := (bits p 2 9).resolve_right bad
  obtain ⟨hs,hc⟩ := groupP ok h hl
  have err (e) : load p (leftArc e) =
      780*l p 0 e + 780*l p 1 e + 648*l p 2 e + 769*l p 3 e := rfl
  have last (e) : l p 3 e = 0 ∨ l p 3 e = 1 := (p 3).flow_eq_zero_or_one _
  rcases hc with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩
  · apply noP ok h hl hs 0 1 (by decide) (by decide) a b
    intro e
    rw [err,unusedP ok p 3 c,abs_le]
    omega
  · apply noP ok h hl hs 0 3 (by decide) (by decide) a c
    intro e
    rw [err,unusedP ok p 1 b,abs_le]
    have := last e
    omega
  apply noP ok h hl hs 1 3 (by decide) (by decide) b c
  intro e
  rw [err,unusedP ok p 0 a,abs_le]
  have := last e
  omega

omit [Fintype V] in
include good in
theorem needQ (h : Fine p) : g p 3 10 = 1 := by
  by_contra bad
  have hl := (bits p 3 10).resolve_right bad
  obtain ⟨ha,hb,hc,hd⟩ := groupQ good h hl
  let f := ![r p 0,r p 1,r p 3]
  apply good.rejects f
  · intro i e
    fin_cases i
    · exact (p 0).flow_eq_zero_or_one _
    · exact (p 1).flow_eq_zero_or_one _
    exact (p 3).flow_eq_zero_or_one _
  · have e1 := otherQ (p:=p) good 0 (by decide)
    have e2 := otherQ (p:=p) good 1 (by decide)
    have e3 : earlyQ p 3 = 1 := by simp [earlyQ,hl]
    intro i z
    fin_cases i <;> simp +decide [f,right_unit good,ha,hb,hd,e1,e2,e3,netAt,goal,endpointBalance]
  intro e
  have t : |780*r p 0 e + 780*r p 1 e + 648*r p 2 e + 769*r p 3 e - Q.ref e| ≤ 780 :=
    h (rightArc e)
  rw [unusedQ good p 2 hc] at t
  simpa +decide [amount,w,Fin.sum_univ_three,f] using t

include ok good in
theorem impossible (h : Fine p) : False := overload h (needP ok h) (needQ good h)

end Msverify.Four

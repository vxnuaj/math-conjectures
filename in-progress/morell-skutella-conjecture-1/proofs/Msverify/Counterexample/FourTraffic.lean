/- The two large gates prevent an uncounted fourth path through either circuit. -/
import Msverify.Counterexample.FourPorts
namespace Msverify.Four

open Toll Toll.Circuit Finset

variable {V W A B : Type} (P : Circuit V A) (Q : Circuit W B)
variable [DecidableEq V] [DecidableEq W] [Fintype A] [Fintype B]
  (ok : P.Works 16 16) (good : Q.Works 731 599)

variable [Fintype V] [Fintype W] [DecidableEq A] [DecidableEq B]
variable {P Q} (p : Routes P Q)


variable {p : Routes P Q}
omit [DecidableEq V] [DecidableEq W] [Fintype V] [Fintype W] [Fintype A] [Fintype B] in
theorem gate_error (h : Fine p) (a : Fin 11) :
    |val (fun i => g p i a) - gateMass a| ≤ 780 := h (gate a)

omit [Fintype W] in
include ok in
theorem otherP (i : Fin 4) (hi : i ≠ 2) :
    earlyP p i = 0 ∧ l p i P.final = g p i 0 := by
  obtain ⟨a,b⟩ := throughP ok p i
  have h := bits p i 9
  simp [earlyP,hi] at b
  have he : earlyP p i = 0 := by simp [earlyP,hi]; omega
  exact ⟨he,by omega⟩

omit [Fintype V] in
include good in
theorem otherQ (i : Fin 4) (hi : i ≠ 3) : earlyQ p i = 0 := by
  have b := (throughQ good p i).2
  have h := bits p i 10
  simp [earlyQ,hi] at b ⊢
  omega

omit [Fintype W] in
include ok in
theorem groupP (h : Fine p) (hl : g p 2 9 = 0) :
    g p 2 0 = 1 ∧
    ((g p 0 0 = 1 ∧ g p 1 0 = 1 ∧ g p 3 0 = 0) ∨
     (g p 0 0 = 1 ∧ g p 1 0 = 0 ∧ g p 3 0 = 1) ∨
     (g p 0 0 = 0 ∧ g p 1 0 = 1 ∧ g p 3 0 = 1)) := by
  have h0 := throughP ok p 2
  have hl0 : earlyP p 2 = 1 := by simp [earlyP,hl]
  have e0 := bits p 2 0
  have h1 : 0 ≤ l p 2 P.final := (p 2).flow_nonneg _
  have h2 : g p 2 0 = 1 := by omega
  have h3 : l p 2 P.final = 0 := by omega
  have hh : |val (fun i => l p i P.final) - 12 * P.ref P.final| ≤ 780 := h (leftArc P.final)
  rw [ok.final,val,abs_le] at hh
  have ha := (otherP (p:=p) ok 0 (by decide)).2
  have hb := (otherP (p:=p) ok 1 (by decide)).2
  have hc := (otherP (p:=p) ok 3 (by decide)).2
  have ja := (junctions p 0).1
  have jb := (junctions p 1).1
  have jc := (junctions p 3).1
  have jl := (junctions p 2).1
  have t := gate_error h 1
  rw [show gateMass 1 = 781 by decide,val,abs_le] at t
  have ea := bits p 0 0
  have eb := bits p 1 0
  have ec := bits p 3 0
  refine ⟨h2,?_⟩
  omega

omit [Fintype V] in
include good in
theorem groupQ (h : Fine p) (hl : g p 3 10 = 0) :
    g p 0 4 = 1 ∧ g p 1 4 = 1 ∧ g p 2 4 = 0 ∧ g p 3 4 = 1 := by
  have eq (i : Fin 4) : g p i 4 =
      earlyQ p i + (g p i 5 + (if i = 0 then 1 else 0) + (if i = 1 then 1 else 0)) := by
    obtain ⟨_,_,ha,hb⟩ := junctions p i
    rw [(throughQ good p i).1,ha,hb]
  have force (i : Fin 4) (hi : earlyQ p i + (if i = 0 then 1 else 0) +
      (if i = 1 then 1 else 0) = 1) : g p i 4 = 1 := by
    have := eq i
    have a := bits p i 4
    have b := bits p i 5
    omega
  have a := force 0 (by rw [otherQ good 0 (by decide)]; decide)
  have b := force 1 (by rw [otherQ good 1 (by decide)]; decide)
  have c := force 3 (by simp +decide [earlyQ,hl])
  have t := gate_error h 4
  rw [show gateMass 4 = 2196 by decide,val,abs_le] at t
  have e := bits p 2 4
  exact ⟨a,b,by omega,c⟩

omit [Fintype V] [Fintype W] in
theorem overload (h : Fine p) (hl : g p 2 9 = 1) (hb : g p 3 10 = 1) : False := by
  have a := (junctions p 2).2.1
  have b := (junctions p 3).2.1
  have c := bits p 0 8
  have d := bits p 1 8
  have e := bits p 2 10
  have f := bits p 3 9
  have t := gate_error h 8
  rw [show gateMass 8 = 626 by decide,val,abs_le] at t
  omega

end Msverify.Four

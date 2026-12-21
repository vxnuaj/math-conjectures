import LabelCounts
noncomputable section
open Finset Matrix Real
open scoped Matrix
namespace Mass.Tables
variable {h m : ℕ}

open Info
variable {z : Param (h*m)} {S : Finset ℝ} {w : ℝ → ℝ}
  {l u : Vec (h*m)} {b : Vec (h+m)} {L E : ℝ}
variable {A : Finset (Labels h m)} {p : Labels h m → ℝ}
  {U : Finset (Pair (h*m))} {q : Pair (h*m) → ℝ}

structure Matching (z : Param (h*m)) (S : Finset ℝ) (w : ℝ → ℝ)
    (A : Finset (Labels h m)) (p : Labels h m → ℝ) (L : ℝ) : Prop where
  law : OnSet A p
  matchAt : ∀ j, push A p (fun x => x j) = probs z S w j
  ent : (∑ j : Fin m, Hfin (options z S j) (probs z S w j)) - L ≤ Hfin A p

theorem optionsOn (hp : Matching z S w A p L) {x : Labels h m} (hx : x ∈ A) (n : p x ≠ 0)
    (j : Fin m) : x j ∈ options z S j := by
  have a := (hp.law.nn x).lt_of_ne n.symm
  have t := a.trans_le (lePush hp.law (fun y => y j) hx)
  rw [hp.matchAt] at t
  exact Classical.byContradiction fun no => t.ne' (pushOff S w (optionAt z j) (x j) no)

theorem preliminary (hc : Cuts S w) (hp : Matching z S w A p L)
    (hq : OnSet U q) (eq : push U q Prod.fst = push A p (table z)) (j : Fin m) :
    push U q (fun x => columns x.1 j) = push S w (roundColumn (columns z j)) := by
  have t := pushSame hq eq (fun y => columns y j)
  refine t.trans ?_
  have a := pushVia hp.law (slots hc z j) (hp.matchAt j) (restore (columns z j))
  simp only [Function.comp_def,tableCols] at a ⊢
  exact a.trans (restoredLaw hc z j)

theorem preliminaryEntropy (hc : Cuts S w) (hp : Matching z S w A p L)
    (hq : OnSet U q) (eq : push U q Prod.fst = push A p (table z)) :
    (∑ j : Fin m, H U q (fun x => columns x.1 j)) ≤ H U q Prod.fst + L := by
  have ee : H U q Prod.fst = Hfin A p :=
    (entSame eq).trans (entInjective hp.law fun _ _ _ _ _ _ e => tableInj z e)
  simp_rw [entSame (preliminary hc hp hq eq _),slotEntropy hc,ee]
  linarith only [hp.ent]

theorem preliminaryMean (hc : Cuts S w) (av : prefixMeans S w z)
    (hq : OnSet U q)
    (eq : ∀ j : Fin m, push U q (fun x => columns x.1 j) =
      push S w (roundColumn (columns z j))) : expected U q Prod.fst = z := by
  apply gridExt
  intro i j
  have a := transferSum hq (f := fun x => columns x.1 j)
    ((eq j).symm ▸ (pushLaw hc.law (roundColumn (columns z j))).off) (fun y : Fin h → ℤ => (y i:ℝ))
  rw [eq j,Info.expect,roundedMean (columns z j) (av j) i] at a
  exact a.symm
end Mass.Tables

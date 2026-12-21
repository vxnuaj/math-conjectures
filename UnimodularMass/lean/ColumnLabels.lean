import TableTransport
import ChoiceStability
noncomputable section
open Finset Matrix Real
open scoped Matrix
namespace Mass.Tables
variable {h m : ℕ}

open Info

abbrev Label (h : ℕ) := Finset (Fin h)
abbrev Labels (h m : ℕ) := Fin m → Label h

def bit (a : Label h) (i : Fin h) : ℕ := if i ∈ a then 1 else 0

theorem bitSmall (a : Label h) (i : Fin h) : bit a i ≤ 1 := by unfold bit; split <;> simp

def marked (z : Fin h → ℝ) (y : Fin h → ℤ) : Label h := univ.filter fun i => y i ≠ ⌊z i⌋

def restore (z : Fin h → ℝ) (a : Label h) (i : Fin h) : ℤ := ⌊z i⌋ + bit a i

theorem recover (z : Fin h → ℝ) (a : Label h) : marked z (restore z a) = a := by
  ext i
  simp [marked,restore,bit]

theorem unmark (z : Fin h → ℝ) {s : ℝ} (hs : 0 < s ∧ s ≤ 1) :
    restore z (marked z (roundColumn z s)) = roundColumn z s := by
  funext i
  have r := roundedNear z hs i
  have t := Int.ceil_le_floor_add_one (z i)
  simp only [restore,bit,marked,mem_filter,mem_univ,true_and]
  split <;> push_cast <;> omega

def optionAt (z : Param (h*m)) (j : Fin m) (s : ℝ) :=
  marked (columns z j) (roundColumn (columns z j) s)

def options (z : Param (h*m)) (S : Finset ℝ) (j : Fin m) := S.image (optionAt z j)

def probs (z : Param (h*m)) (S : Finset ℝ) (w : ℝ → ℝ) (j : Fin m) :=
  push S w (optionAt z j)

def table (z : Param (h*m)) (x : Labels h m) : Vec (h*m) :=
  flatten fun j => restore (columns z j) (x j)

theorem tableCols (z : Param (h*m)) (x : Labels h m) (j : Fin m) :
    columns (table z x) j = restore (columns z j) (x j) :=
  congrFun (colsFlat _) j

theorem tableCell (z : Param (h*m)) (x : Labels h m) (j : Fin m) (i : Fin h) :
    table z x (cell i j) = ⌊z (cell i j)⌋ + bit (x j) i := congrFun (tableCols z x j) i

theorem tableInj (z : Param (h*m)) : Function.Injective (table (h := h) (m := m) z) := by
  intro x y e
  funext j
  have a := congrArg (fun X => marked (columns z j) (columns X j)) e
  simpa only [tableCols,recover] using a

variable {z : Param (h*m)} {S : Finset ℝ} {w : ℝ → ℝ} {j : Fin m} {a : Label h}

theorem slots (hc : Cuts S w) (z : Param (h*m)) (j : Fin m) :
    OnSet (options z S j) (probs z S w j) := pushLaw hc.law _

theorem optionRound (hc : Cuts S w) (ha : a ∈ options z S j) :
    ∃ s ∈ S, restore (columns z j) a = roundColumn (columns z j) s := by
  obtain ⟨s,hs,rfl⟩ := mem_image.mp ha
  exact ⟨s,hs,unmark _ (hc.range _ hs)⟩

theorem restoredLaw (hc : Cuts S w) (z : Param (h*m)) (j : Fin m) :
    push (options z S j) (probs z S w j) (restore (columns z j)) =
    push S w (roundColumn (columns z j)) := by
  rw [options,probs,pushComp]
  exact pushCongr fun s hs _ => unmark _ (hc.range s hs)

theorem slotEntropy (hc : Cuts S w) (z : Param (h*m)) (j : Fin m) :
    H S w (roundColumn (columns z j)) = Hfin (options z S j) (probs z S w j) := by
  rw [← entSame (restoredLaw hc z j)]
  apply entInjective (slots hc z j)
  intro x _ _ y _ _ e
  exact (recover _ _).symm.trans ((congrArg (marked (columns z j)) e).trans (recover _ _))

theorem labelMean (hc : Cuts S w) (av : prefixMeans S w z) (j : Fin m) (i : Fin h) :
    (∑ a ∈ options z S j, (bit a i : ℝ)*probs z S w j a) =
      z (cell i j) - ⌊z (cell i j)⌋ := by
  have q := slots hc z j
  have e := transferSum q (f := restore (columns z j))
    ((restoredLaw hc z j).symm ▸ (pushLaw hc.law (roundColumn (columns z j))).off)
    (fun x => (x i : ℝ))
  rw [restoredLaw hc z j,Info.expect,roundedMean (columns z j) (av j) i] at e
  simp only [restore,Int.cast_add,Int.cast_natCast,mul_add,sum_add_distrib,← sum_mul,q.norm,one_mul] at e
  change _ = columns z j i - ⌊columns z j i⌋
  rw [eq_sub_iff_add_eq',sum_congr rfl (fun a (_ : a ∈ options z S j) => mul_comm _ (probs z S w j a))]
  exact e.symm
end Mass.Tables

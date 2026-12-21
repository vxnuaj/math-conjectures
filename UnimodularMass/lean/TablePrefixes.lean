import MarginMatrix
import BlockEntropy
noncomputable section
open Finset Matrix Real
open scoped Matrix
namespace Mass.Tables
variable {h m : ℕ}

open Info
variable {K : Type} [AddCommGroup K]

def pre (x : Fin h → K) (l : Fin (h+1)) := ∑ i, if i.val < l.val then x i else 0

def delta (y : Fin (h+1) → K) (i : Fin h) := y i.succ - y i.castSucc

theorem preZero (x : Fin h → K) : pre x 0 = 0 := by simp [pre]

theorem preLast (x : Fin h → K) : pre x (Fin.last h) = ∑ i, x i := by
  simp [pre]

theorem preStep (x : Fin h → K) (i : Fin h) : pre x i.succ = pre x i.castSucc + x i := by
  have a (r : Fin h) : (if r.val < i.succ.val then x r else 0) =
      (if r.val < i.castSucc.val then x r else 0) + if r = i then x i else 0 := by
    by_cases e : r = i
    · simp [e]
    rw [if_neg e,add_zero]
    have c : r.val < i.succ.val ↔ r.val < i.castSucc.val := by
      change r.val < i.val + 1 ↔ r.val < i.val
      omega
    simp only [c]
  simp only [pre,a,sum_add_distrib,sum_ite_eq',mem_univ,if_true]

theorem deltaPre (x : Fin h → K) : delta (pre x) = x := by
  funext i
  rw [delta,preStep,add_sub_cancel_left]

theorem preDelta (x : Fin (h+1) → K) (hx : x 0 = 0) : pre (delta x) = x := by
  ext i
  induction i using Fin.induction with
  | zero => rw [preZero,hx]
  | succ i ih => rw [preStep,ih,delta,add_sub_cancel]

theorem preInj : Function.Injective (pre (h := h) (K := K)) :=
  Function.LeftInverse.injective deltaPre

def roundColumn (x : Fin h → ℝ) (s : ℝ) : Fin h → ℤ :=
  delta fun l => bump s (pre x l)

theorem roundedPrefix (x : Fin h → ℝ) {s : ℝ} (hs : 0 < s ∧ s ≤ 1) :
    pre (roundColumn x s) = fun l => bump s (pre x l) := by
  refine preDelta _ ?_
  rw [preZero]
  simpa using bumpInt hs 0

theorem roundedSum {x : Fin h → ℝ} {b : ℤ} (hx : ∑ i, x i = b)
    {s : ℝ} (hs : 0 < s ∧ s ≤ 1) : ∑ i, roundColumn x s i = b := by
  rw [← preLast,roundedPrefix _ hs]
  exact (congrArg (bump s) ((preLast x).trans hx)).trans (bumpInt hs b)

theorem roundedNear (x : Fin h → ℝ) {s : ℝ} (hs : 0 < s ∧ s ≤ 1) (i : Fin h) :
    ⌊x i⌋ ≤ roundColumn x s i ∧ roundColumn x s i ≤ ⌈x i⌉ := by
  have b := bumpDiff hs (pre x i.succ) (pre x i.castSucc)
  have h : pre x i.succ - pre x i.castSucc = x i := congrFun (deltaPre x) i
  rw [h] at b
  exact b

theorem roundedMean (x : Fin h → ℝ) {S : Finset ℝ} {w : ℝ → ℝ}
    (he : ∀ l, ∑ s ∈ S, w s * (bump s (pre x l):ℝ) = pre x l) (i : Fin h) :
    ∑ s ∈ S, w s * (roundColumn x s i:ℝ) = x i := by
  simp only [roundColumn,delta,Int.cast_sub,mul_sub,sum_sub_distrib,he]
  exact congrFun (deltaPre x) i
end Mass.Tables

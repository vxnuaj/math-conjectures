import TableLaw
noncomputable section
open Finset Matrix Real
open scoped Matrix
namespace Mass.Tables.Four
open Info

def A : Grid 4 3 ℤ := ![![1,0,0,0], ![1,0,1,0], ![0,1,0,0]]
def B : Grid 4 3 ℤ := ![![0,0,1,0], ![0,1,0,1], ![0,0,0,1]]
def Z : Grid 4 3 ℝ := fun j i => ((A j i:ℝ) + (B j i:ℝ))/2

theorem pair :
    (∀ j i, (A j i = 0 ∨ A j i = 1) ∧ (B j i = 0 ∨ B j i = 1)) ∧
    (∀ j, (∑ i, A j i) = ![1,2,1] j ∧ (∑ i, B j i) = ![1,2,1] j) ∧
    (∀ i, (∑ j, A j i) + (∑ j, B j i) = 2) ∧
    (∀ j i, pre (A j) i = pre (B j) i ∨ pre (A j) i = pre (B j) i + 1) := by
  decide

theorem totals (i : Fin 4) : (∑ j, Z j i) = 1 := by
  unfold Z
  rw [← sum_div,sum_add_distrib,← Int.cast_sum,← Int.cast_sum,← Int.cast_add,pair.2.2.1]
  norm_num

theorem middle (j : Fin 3) (i : Fin 5) :
    pre (Z j) i = ((↑(pre (A j) i):ℝ) + (↑(pre (B j) i):ℝ))/2 := by
  simp only [pre,Z,Int.cast_sum,Int.cast_ite,Int.cast_zero,← sum_add_distrib,sum_div]
  apply sum_congr rfl
  intro a _
  split <;> simp

theorem step {s : ℝ} (hs : 0 < s ∧ s ≤ 1) (j : Fin 3) (i : Fin 5) :
    bump s (pre (Z j) i) = if s ≤ 1/2 then pre (B j) i else pre (A j) i := by
  rw [middle]
  rcases pair.2.2.2 j i with e | e
  · rw [e,ite_self,show ((↑(pre (B j) i):ℝ) + (↑(pre (B j) i):ℝ))/2 = ↑(pre (B j) i) by ring,
      bumpInt hs]
  rw [e,Int.cast_add,Int.cast_one,show ((↑(pre (B j) i):ℝ)+1+(↑(pre (B j) i):ℝ))/2 =
    1/2 + ↑(pre (B j) i) by ring,bumpAdd]
  split
  · have a := Int.lt_ceil.mpr (show (↑(0:ℤ):ℝ) < 1/2+s by push_cast; linarith [hs.1])
    have b := Int.ceil_le.mpr (show 1/2+s ≤ (↑(1:ℤ):ℝ) by push_cast; linarith)
    unfold bump
    omega
  have a := Int.lt_ceil.mpr (show (↑(1:ℤ):ℝ) < 1/2+s by push_cast; linarith)
  have b := Int.ceil_le.mpr (show 1/2+s ≤ (↑(2:ℤ):ℝ) by push_cast; linarith [hs.2])
  unfold bump
  omega

theorem alternatives {s : ℝ} (hs : 0 < s ∧ s ≤ 1) (j : Fin 3) :
    roundColumn (Z j) s = if s ≤ 1/2 then B j else A j := by
  apply preInj
  rw [roundedPrefix _ hs]
  split <;> ext i <;> rw [step hs] <;> simp_all

def S : Finset ℝ := {1/2,1}
def p (s : ℝ) := if s ∈ S then (1:ℝ)/2 else 0

theorem offsets : Cuts S p ∧ prefixMeans (h := 4) (m := 3) S p (flatten Z) := by
  have pos (x) (hx : x ∈ S) : 0 < p x := by simp [p,hx]
  refine ⟨⟨⟨fun x => by unfold p; split <;> norm_num,
    fun x hx => if_neg hx,by norm_num [p,S]⟩,pos,?_,?_⟩,?_⟩
  · intro x hx
    simp [S] at hx
    rcases hx with rfl|rfl <;> norm_num
  · intro x hx
    simp [S] at hx
    rcases hx with rfl|rfl <;> norm_num [sum_filter,S,p]
  intro j i
  rw [colsFlat]
  norm_num [S,p,step (show 0 < (1:ℝ)/2 ∧ (1:ℝ)/2 ≤ 1 by norm_num),
    step (show 0 < (1:ℝ) ∧ (1:ℝ) ≤ 1 by norm_num)]
  rw [middle]
  ring

theorem laws (j : Fin 3) (y : Fin 4 → ℤ) : push S p (roundColumn (Z j)) y =
    (if B j = y then (1:ℝ)/2 else 0) + if A j = y then (1:ℝ)/2 else 0 := by
  norm_num [push,sum_filter,S,p,alternatives (show 0 < (1:ℝ)/2 ∧ (1:ℝ)/2 ≤ 1 by norm_num),
    alternatives (show 0 < (1:ℝ) ∧ (1:ℝ) ≤ 1 by norm_num)]

theorem parity (Y : Grid 4 3 ℤ) (hy : ∀ j, Y j = A j ∨ Y j = B j) :
    (∑ j, Y j 0) + (∑ j, Y j 2) = 1 ∨ (∑ j, Y j 0) + (∑ j, Y j 2) = 3 := by
  rcases hy 0 with a|a <;> rcases hy 1 with b|b <;> rcases hy 2 with c|c <;>
    simp [Fin.sum_univ_succ,a,b,c] <;> decide

theorem impossible {α : Type} {U : Finset α} {q : α → ℝ} (hq : OnSet U q)
    (Y : α → Grid 4 3 ℤ) {T : Finset ℝ} {w : ℝ → ℝ} (ht : Cuts T w)
    (columnsLaw : ∀ j, push U q (fun x => Y x j) = push T w (roundColumn (Z j))) :
    ¬ (∀ x ∈ U, q x ≠ 0 → ∀ i, (∑ j, Y x j i) = 1) := by
  intro bad
  obtain ⟨x,hx,h⟩ : ∃ x ∈ U, q x ≠ 0 := by
    by_contra! e
    exact one_ne_zero (hq.norm.symm.trans (sum_eq_zero e))
  have hy (j) : Y x j = A j ∨ Y x j = B j := by
    have a := pushPos hq (fun x => Y x j) h
    rw [columnsLaw j] at a
    obtain ⟨s,hs,_,e⟩ := pushPiece ht.law a
    rw [alternatives (ht.range s hs)] at e
    split at e
    · exact .inr e.symm
    exact .inl e.symm
  have a := parity _ hy
  rw [bad x hx h 0,bad x hx h 2] at a
  omega
end Mass.Tables.Four

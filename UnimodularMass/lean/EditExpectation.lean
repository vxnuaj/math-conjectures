import TableFraction
noncomputable section
open Finset Matrix Real
open scoped Matrix
namespace Mass.Tables
variable {h m : ℕ}

open Info
variable {z : Param (h*m)} {S : Finset ℝ} {w : ℝ → ℝ}
  {l u : Vec (h*m)} {b : Vec (h+m)} {L E : ℝ}
variable {A : Finset (Labels h m)} {p : Labels h m → ℝ}
variable {D : Labels h m → Grid h m ℝ}

theorem oneChange {y a : ℤ} {k : ℕ} (hk : k ≤ 1) (lo : a ≤ y) (hi : y ≤ a+1) :
    (if a+(k:ℤ)-y = 0 then (0:ℝ) else 1) =
      if k = 0 then (y:ℝ)-a else (a:ℝ)+1-y := by
  rcases (show y = a ∨ y = a+1 by omega) with rfl|rfl <;>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl|rfl <;> simp

theorem expectedEdit (z : Param (h*m)) {x : Labels h m} {M : Grid h m ℝ}
    (box : M ∈ Set.Icc 0 1) {r : Vec (h*m) → ℝ} (hr : OnSet (around z) r)
    (eq : bary (around z) r = fraction z M) (i : Fin h) (j : Fin m) :
    ∑ y ∈ around z, (if (table z x-y) (cell i j) = 0 then (0:ℝ) else 1)*r y =
      |(M-mask x) j i| := by
  let l := cell i j
  have e (y) (hy : y ∈ around z) : (if (table z x-y) l = 0 then (0:ℝ) else 1) =
      if bit (x j) i = 0 then (y l:ℝ)-⌊z l⌋ else (⌊z l⌋:ℝ)+1-y l := by
    rw [Pi.sub_apply,show table z x l = _ from tableCell z x j i]
    exact oneChange (bitSmall _ _) ((mem_Icc.mp hy).1 l)
      (((mem_Icc.mp hy).2 l).trans (Int.ceil_le_floor_add_one _))
  have f : ∑ y ∈ around z, (y l:ℝ)*r y = (⌊z l⌋:ℝ) + M j i :=
    (congrFun eq l).trans (fractionCell z M i j)
  change (∑ y ∈ around z, (if (table z x-y) l = 0 then (0:ℝ) else 1)*r y) = |M j i - bit (x j) i|
  rw [sum_congr rfl (fun y hy => congrArg (· * r y) (e y hy))]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (bitSmall (x j) i) with k|k
  · simp only [k,if_true,Nat.cast_zero,sub_zero,sub_mul,sum_sub_distrib,← mul_sum,hr.norm,
      mul_one,abs_of_nonneg (show 0 ≤ M j i from box.1 j i)]
    rw [f]
    ring
  simp only [k,one_ne_zero,if_false,Nat.cast_one,sub_mul,sum_sub_distrib,← mul_sum,hr.norm,mul_one]
  rw [f,abs_of_nonpos (sub_nonpos.mpr (show M j i ≤ 1 from box.2 j i))]
  ring

theorem expectedChanges (z : Param (h*m)) {x : Labels h m} {M : Grid h m ℝ}
    (box : M ∈ Set.Icc 0 1) {r : Vec (h*m) → ℝ} (hr : OnSet (around z) r)
    (eq : bary (around z) r = fraction z M) :
    ∑ y ∈ around z, changed (table z x,y)*r y = Repair.length (M-mask x) := by
  simp only [changed,Edits.edits,sum_mul]
  rw [sum_comm,sumCells,Repair.length]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => expectedEdit z box hr eq i j
end Mass.Tables

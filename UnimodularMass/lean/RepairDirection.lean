import InfoBasic
noncomputable section
open Finset Real
namespace Mass.Repair
variable {J I : Type} [Fintype J] [Fintype I]

abbrev Board (J I : Type) := J → I → ℝ

def row (X : Board J I) (i : I) := ∑ j, X j i
def col (X : Board J I) (j : J) := ∑ i, X j i
def length (X : Board J I) := ∑ j, ∑ i, |X j i|

variable [DecidableEq I] {X Y D P : Board J I} {a b c : I}

def jump (a b i : I) := (if i = b then (1:ℝ) else 0) - (if i = a then 1 else 0)

structure Path (X Y : Board J I) (a b : I) (D : Board J I) : Prop where
  gain : ∀ j i, 0 < D j i → X j i < Y j i
  lose : ∀ j i, D j i < 0 → Y j i < X j i
  same : ∀ j, col D j = 0
  flow : ∀ i, row D i = jump a b i

theorem emptyPath (X Y : Board J I) (a : I) : Path X Y a a 0 := by
  constructor <;> simp [col,row,jump]

omit [DecidableEq I] in
theorem lengthAdd (A B : Board J I) : length (A+B) ≤ length A + length B := by
  rw [length,length,length,← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  rw [← sum_add_distrib]
  exact sum_le_sum fun i _ => abs_add_le (A j i) (B j i)

theorem Path.append (u : Path X Y a b D) (v : Path X Y b c P) : Path X Y a c (D+P) := by
  constructor
  · intro j i h
    change 0 < D j i + P j i at h
    rcases lt_or_ge 0 (D j i) with p|p
    · exact u.gain j i p
    · exact v.gain j i (by linarith)
  · intro j i h
    change D j i + P j i < 0 at h
    rcases lt_or_ge (D j i) 0 with p|p
    · exact u.lose j i p
    · exact v.lose j i (by linarith)
  · intro j
    have e : col (D+P) j = col D j + col P j := sum_add_distrib
    rw [e,u.same,v.same,add_zero]
  intro i
  have e : row (D+P) i = row D i + row P i := sum_add_distrib
  rw [e,u.flow,v.flow]
  unfold jump
  ring

theorem edge {j : J} (ha : Y j a < X j a) (hb : X j b < Y j b) :
    ∃ P, Path X Y a b P ∧ length P ≤ 2 := by
  classical
  let P : Board J I := fun l i => if l = j then jump a b i else 0
  refine ⟨P,⟨?_,?_,?_,?_⟩,?_⟩
  · intro l i h
    by_cases e : l = j
    · subst l
      by_cases f : i = b
      · subst i; exact hb
      · simp [P,jump,f] at h
        split at h <;> norm_num at h
    · simp [P,e] at h
  · intro l i h
    by_cases e : l = j
    · subst l
      by_cases f : i = a
      · subst i; exact ha
      · simp [P,jump,f] at h
        split at h <;> norm_num at h
    · simp [P,e] at h
  · intro l
    by_cases e : l = j <;> simp [col,P,e,jump,sum_sub_distrib]
  · intro i; simp [row,P]
  · rw [length,sum_eq_single_of_mem j (mem_univ _)]
    · have le (i : I) (_ : i ∈ univ) : |P j i| ≤
          (if i = b then (1:ℝ) else 0) + (if i = a then 1 else 0) := by
        simp only [P,if_true,jump]
        split_ifs <;> norm_num
      exact (sum_le_sum le).trans (by rw [sum_add_distrib]; norm_num)
    · intro l _ e; simp [P,e]
end Mass.Repair

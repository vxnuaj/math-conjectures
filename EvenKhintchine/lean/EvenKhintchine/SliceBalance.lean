import EvenKhintchine.SliceMargin

noncomputable section
namespace EK.Slice
open Finset

def budget (n : ℕ) (q L B H : ℝ) :=
  if n < 39 then smallBudget n q L H else largeBudget q L B H

def balance (n : ℕ) (q L B H k : ℝ) :=
  if k=1 then 79/20*L-budget n q L B H else margin q L H k

def level (j : ℕ) : ℝ := 2*j+1

theorem level_zero : level 0 = 1 := by norm_num [level]
theorem level_succ (j : ℕ) : level (j+1) = level j+2 := by push_cast [level];ring
theorem level_one (j : ℕ) : 1 ≤ level j := by unfold level; simp
theorem level_strong {j : ℕ} (h : 1 ≤ j) : level j = 3 ∨ 5 ≤ level j := by
  rcases eq_or_lt_of_le h with hj|hj
  · left;norm_num [← hj,level]
  right
  unfold level
  have : (2:ℝ) ≤ j := by exact_mod_cast (show 2 ≤ j by omega)
  linarith

def installment (n : ℕ) (f : ℝ → ℝ) (j : ℕ) :=
  if j=0 then -(intensity n 1*firstFour n f)
  else if j<5 then intensity n (level j)*f (level j) else 0

def offset (n : ℕ) (q H : ℝ) (j : ℕ) :=
  if n<39 ∨ j=0 then 0 else intensity n (level j)*buffer q (level j)*H

def schedule (n : ℕ) (q L H : ℝ) : ℝ → ℝ :=
  if n<39 then spare q L H else fun _ => 29/20*L

variable {n j : ℕ} {q L B C D : ℝ}

theorem installment_sum (hn : 7 ≤ n) (f : ℝ → ℝ) :
    ∑ j ∈ range n, installment n f j = 0 := by
  have ht (k : ℝ) (hk : 1 ≤ k) := intensity_step (by omega : 3 ≤ n) hk
  have h : (∑ j ∈ range 5, installment n f j) = 0 := by
    norm_num [sum_range_succ,installment,level,firstFour]
    have h3 := ht 1 le_rfl
    have h5 := ht 3 (by norm_num)
    have h7 := ht 5 (by norm_num)
    have h9 := ht 7 (by norm_num)
    norm_num at h3 h5 h7 h9
    rw [h9,h7,h5,h3]
    ring
  conv_lhs => arg 1; rw [← Nat.add_sub_of_le (show 5 ≤ n by omega)]
  rw [sum_range_add,h,zero_add]
  apply sum_eq_zero
  intro j _
  rw [installment,if_neg (by omega),if_neg (by omega)]

theorem offset_sum (hn : 7 ≤ n) (q H : ℝ) :
    ∑ j ∈ range n, (offset n q H j-offset n q H (j+1)) = 0 := by
  have hv : (n:ℝ)-2 < level n := by
    unfold level;linarith [Nat.cast_nonneg (α:=ℝ) n]
  have he := sum_range_sub (offset n q H) n
  have h0 : offset n q H 0 = 0 := by simp [offset]
  have h1 : offset n q H n = 0 := by simp [offset,intensity_vanish (by omega : 3 ≤ n) hv]
  rw [sum_sub_distrib,h0,h1] at he
  rw [sum_sub_distrib]
  linarith

theorem first_balance (hn : 7 ≤ n) (hq : 0 < q) (hu : q ≤ 1)
    (h : Region L B C D) (hh : 0 ≤ initial n L B) :
    installment n (schedule n q L (initial n L B)) 0 +
        (offset n q (initial n L B) 0-offset n q (initial n L B) (0+1)) ≤
      intensity n (level 0)*balance n q L B (initial n L B) (level 0) := by
  have hi := intensity_nn (by omega : 3 ≤ n) 1
  by_cases hs : n < 39
  · simp [installment,offset,balance,level_zero,schedule,budget,hs,smallBudget]
  have hN : (39:ℝ) ≤ n := by exact_mod_cast (le_of_not_gt hs)
  have ht := intensity_step (by omega : 3 ≤ n) (le_refl (1:ℝ))
  norm_num at ht
  norm_num [installment,offset,balance,level,schedule,budget,hs,ht]
  linarith only [mul_le_mul_of_nonneg_left (margin_initial hq hu hN h.nn.1 h.nn.2 hh) hi]

theorem later_balance (hn : 7 ≤ n) (hq : 0 < q) (hu : q ≤ 1)
    (h : Region L B C D) (hh : 0 ≤ initial n L B) (hj : 1 ≤ j) :
    installment n (schedule n q L (initial n L B)) j +
        (offset n q (initial n L B) j-offset n q (initial n L B) (j+1)) ≤
      intensity n (level j)*balance n q L B (initial n L B) (level j) := by
  have hi := intensity_nn (by omega : 3 ≤ n) (level j)
  have hk := level_strong hj
  have h3 : 3 ≤ level j := by rcases hk with ht|ht <;> linarith
  rw [balance,if_neg (by linarith),installment,if_neg (by omega)]
  by_cases hs : n < 39
  · simp only [schedule,offset,hs,true_or,if_true,sub_zero,add_zero]
    split
    · exact mul_le_mul_of_nonneg_left (margin_spare hq hu hk h.nn.1 hh) hi
    have hl : 11 ≤ level j := by
      have : (5:ℝ) ≤ j := by exact_mod_cast (show 5 ≤ j by omega)
      unfold level;linarith
    exact mul_nonneg hi (margin_end hq hu hl h hh (by exact_mod_cast
      (show n ≤ 38 by omega)))
  have hg := mul_le_mul_of_nonneg_left (margin_step hq hu h3 (Nat.cast_nonneg n) h hh) hi
  simp only [schedule,offset,hs,false_or,if_neg (by omega : j ≠ 0),
    if_neg (by omega : j+1 ≠ 0),if_false,level_succ,
    intensity_step (by omega : 3 ≤ n) (level_one j)]
  split
  · linarith only [hg]
  linarith only [hg,mul_nonneg hi h.nn.1]

theorem balance_sum (hn : 7 ≤ n) (hq : 0 < q) (hu : q ≤ 1)
    (h : Region L B C D) (hh : 0 ≤ initial n L B) :
    0 ≤ ∑ j ∈ range n, intensity n (level j)*balance n q L B (initial n L B) (level j) := by
  have he : 0 = (∑ j ∈ range n, installment n (schedule n q L (initial n L B)) j) +
      ∑ j ∈ range n, (offset n q (initial n L B) j-offset n q (initial n L B) (j+1)) := by
    rw [installment_sum hn,offset_sum hn,add_zero]
  rw [he,← sum_add_distrib]
  apply sum_le_sum
  intro j _
  rcases j with _|j
  · exact first_balance hn hq hu h hh
  exact later_balance hn hq hu h hh (by omega)

end EK.Slice

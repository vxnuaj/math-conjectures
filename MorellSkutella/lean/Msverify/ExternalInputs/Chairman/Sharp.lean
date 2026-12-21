/-
Liu and Reis, arXiv:2511.18546v1, Proposition 3 (p. 2 and §5, p. 9).
With m = r + 1 rows the construction uses r unit-weight columns.
-/
import Msverify.ExternalInputs.Chairman.Assignment

namespace Msverify.ExternalInputs.Chairman

open Finset

variable {r : ℕ}

private noncomputable def share (r : ℕ) (j : ℕ) : ℝ :=
  if j = 0 then 1 / (2 * (r : ℝ)) else 1 / r

private noncomputable def exampleMatrix (r i j : ℕ) : ℝ :=
  if i = r then (if j = 0 then 1 / 2 else 0) else share r j

private lemma feasible (hr : 0 < r) :
    FractionalAssignment (r+1) r (exampleMatrix r) := by
  have hp : 1 ≤ (r : ℝ) := by exact_mod_cast hr
  have hpos : (0 : ℝ) < r := by linarith
  constructor
  · intro i _ j _
    have unit (z : ℝ) (hz : 1 ≤ z) : 0 ≤ 1 / z ∧ 1 / z ≤ 1 := by
      have pos : 0 < z := by linarith
      exact ⟨by positivity, (div_le_iff₀ pos).mpr (by linarith)⟩
    unfold exampleMatrix
    split
    · split <;> norm_num
    · unfold share
      split
      · exact unit _ (by linarith)
      · exact unit _ hp
  · intro j _
    rw [sum_range_succ]
    have sum : (∑ i ∈ range r, exampleMatrix r i j) = r * share r j := by
      calc
        _ = ∑ _i ∈ range r, share r j := sum_congr rfl fun i hi =>
          if_neg (mem_range.mp hi).ne
        _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]
    rw [sum, exampleMatrix, if_pos rfl]
    unfold share
    split_ifs <;> field_simp <;> ring

private lemma small_total (hr : 0 < r) {i : ℕ} (hi : i < r) :
    ∑ j ∈ range r, exampleMatrix r i j = 1 - 1 / (2 * (r : ℝ)) := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  rw [sum_range_succ']
  simp [exampleMatrix, hi.ne, share]
  field_simp
  ring

private lemma small_missing (hr : 0 < r) {y : ℕ → ℕ → ℝ}
    (hy : IntegralAssignment (r+1) r y) (hzero : ∀ i < r, y i 0 = 0) :
    ∃ i < r, ∀ j < r, y i j = 0 := by
  by_contra! h
  have nonneg (i) (hi : i < r+1) (j) (hj : j < r) : 0 ≤ y i j := by
    rcases hy.1 i hi j hj with hz | ho <;> simp [*]
  have low (i) (hi : i ∈ range r) : 1 ≤ ∑ j ∈ range r, y i j := by
    have hi' := mem_range.mp hi
    obtain ⟨j, hj, hn⟩ := h i hi'
    have one := (hy.1 i (by omega) j hj).resolve_left hn
    rw [← one]
    exact single_le_sum (fun k hk => nonneg i (by omega) k (mem_range.mp hk)) (mem_range.mpr hj)
  have count := sum_le_sum low
  rw [sum_const, card_range, nsmul_eq_mul, mul_one, sum_comm] at count
  have high (j) (hj : j ∈ range r) :
      ∑ i ∈ range r, y i j ≤ if j = 0 then (0 : ℝ) else 1 := by
    split
    · subst j
      exact le_of_eq (sum_eq_zero fun i hi => hzero i (mem_range.mp hi))
    · have hsum := hy.2 j (mem_range.mp hj)
      rw [sum_range_succ] at hsum
      linarith [nonneg r (by omega) j (mem_range.mp hj)]
  have hle := count.trans (sum_le_sum high)
  obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  rw [sum_range_succ'] at hle
  norm_num at hle

/-- The constant in E10 is attained as a lower bound, already for
unit weights. In particular, the universal bound cannot be made strict. -/
theorem sharp (m : ℕ) (hm : 1 < m) :
    ∃ x, FractionalAssignment m (m-1) x ∧
      ∀ y, IntegralAssignment m (m-1) y →
        ∃ i < m, ∃ t, 0 < t ∧ t ≤ m-1 ∧
          1 - 1 / (2 * (m : ℝ) - 2) ≤ |∑ j ∈ range t, (x i j - y i j)| := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  have hr : 0 < r := by omega
  rw [Nat.succ_sub_one]
  refine ⟨exampleMatrix r, feasible hr, fun y hy => ?_⟩
  rw [show 2 * (r.succ : ℝ) - 2 = 2 * (r : ℝ) by push_cast; ring]
  by_cases hz : ∀ i < r, y i 0 = 0
  · obtain ⟨i, hi, hmiss⟩ := small_missing hr hy hz
    refine ⟨i, by omega, r, hr, le_rfl, ?_⟩
    rw [sum_sub_distrib, small_total hr hi, sum_eq_zero fun j hj => hmiss j (mem_range.mp hj),
      sub_zero]
    exact le_abs_self _
  · push Not at hz
    obtain ⟨i, hi, hne⟩ := hz
    have one := (hy.1 i (by omega) 0 hr).resolve_left hne
    refine ⟨i, by omega, 1, by decide, hr, ?_⟩
    simp only [sum_range_one, exampleMatrix, if_neg hi.ne, share, if_true, one]
    rw [abs_sub_comm]
    exact le_abs_self _

end Msverify.ExternalInputs.Chairman

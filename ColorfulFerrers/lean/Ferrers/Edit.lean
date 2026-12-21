import Ferrers.Distance
open Finset
noncomputable section
namespace Ferrers
variable {m : ℕ} {J : Type} [Fintype J] (C : J → Finset (Fin m))

def skew (i j : Fin m) : ℝ := ∑ a, if i ∈ C a ∧ j ∉ C a then 1 else 0
def discord (i j : Fin m) : ℝ := if i < j then skew C i j else 0
def crossings := ∑ i, ∑ j, if i < j then skew C i j * skew C j i else 0
def moves := ∑ a, ((wrongOnes (C a)).card : ℝ)
def outdegree (i : Fin m) : ℕ := (univ.filter fun a => i ∈ C a).card

theorem skew_pos (i j : Fin m) : 0 ≤ skew C i j :=
  sum_nonneg fun _ _ => by split <;> norm_num

theorem sorted_discord (h : Monotone (outdegree C)) (i j : Fin m) :
    discord C i j ^ 2 ≤ if i < j then skew C i j * skew C j i else 0 := by
  by_cases lt : i < j
  · simp only [discord,if_pos lt,sq]
    apply mul_le_mul_of_nonneg_left _ (skew_pos _ _ _)
    have eq : skew C i j - skew C j i = (outdegree C i : ℝ) - outdegree C j := by
      simp only [skew,outdegree,card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,
        Nat.cast_zero,← sum_sub_distrib]
      apply sum_congr rfl
      intro a _
      by_cases u : i ∈ C a <;> by_cases v : j ∈ C a <;> simp [u,v]
    exact sub_nonpos.mp (eq.le.trans (sub_nonpos.mpr (by exact_mod_cast h lt.le)))
  simp [discord,lt]

theorem billing (t : ℝ) :
    ∑ a, bill t (C a) = ∑ p : Fin m × Fin m, wt t p.1 p.2 * discord C p.1 p.2 := by
  rw [Fintype.sum_prod_type]
  unfold bill
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  by_cases lt : i < j
  · simp only [discord,if_pos lt,skew,mul_sum,mul_ite,mul_one,mul_zero]
  simp [discord,lt,wt]

theorem bill_sq (h : Monotone (outdegree C)) (t : ℝ) (ht : 0 < t) :
    (∑ a, bill t (C a))^2 ≤ (m / t) * crossings C := by
  rw [billing]
  refine (sum_mul_sq_le_sq_mul_sq univ (fun p : Fin m × Fin m => wt t p.1 p.2)
    (fun p => discord C p.1 p.2)).trans ?_
  apply mul_le_mul _ _ (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
  · rw [Fintype.sum_prod_type]
    simpa [div_eq_mul_inv] using sum_le_sum (s := univ) (fun i _ => wt_sq t ht (i : Fin m))
  · rw [Fintype.sum_prod_type]
    exact sum_le_sum fun i _ => sum_le_sum fun j _ => sorted_discord C h i j

theorem cubic (h : Monotone (outdegree C)) :
    (2 * moves C)^3 ≤ 64 * m * Fintype.card J * crossings C := by
  have hn : 0 ≤ crossings C := sum_nonneg fun i _ => sum_nonneg fun j _ => by
    split <;> [exact mul_nonneg (skew_pos _ _ _) (skew_pos _ _ _);exact le_rfl]
  by_cases z : moves C = 0
  · rw [z,mul_zero,zero_pow (by decide : 3 ≠ 0)];positivity
  have pos : 0 < moves C := lt_of_le_of_ne (sum_nonneg fun a _ => by positivity) (Ne.symm z)
  have npos : 0 < (Fintype.card J : ℝ) := by
    by_contra! bad
    have he : Fintype.card J = 0 := by exact_mod_cast (le_antisymm bad (by positivity))
    letI := Fintype.card_eq_zero_iff.mp he
    exact z (by simp [moves])
  let t := 2 * moves C / Fintype.card J
  have ht : 0 < t := by unfold t;positivity
  have e : t * Fintype.card J = 2 * moves C := div_mul_cancel₀ _ npos.ne'
  have total := sum_le_sum (s := univ) fun a _ => bill_le t ht (C a)
  rw [sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,card_univ,mul_comm _ t,e,← mul_sum] at total
  have u : moves C ≤ 4 * ∑ a, bill t (C a) := by
    change 6 * moves C - _ ≤ _ at total
    linarith only [total]
  have v := (pow_le_pow_left₀ pos.le u 2)
  rw [mul_pow] at v
  have b := bill_sq C h t ht
  rw [div_mul_eq_mul_div,le_div_iff₀ ht] at b
  have w : moves C ^ 2 * t ≤ 4^2 * (m * crossings C) := (mul_le_mul_of_nonneg_right v ht.le).trans
    (by rw [mul_assoc];exact mul_le_mul_of_nonneg_left b (sq_nonneg 4))
  have y := mul_le_mul_of_nonneg_right w npos.le
  rw [mul_assoc (moves C ^ 2),e] at y
  linarith only [y]
end Ferrers

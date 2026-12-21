import Peeling
noncomputable section
open Matrix Finset Real Filter
open scoped Matrix
namespace Mass.Flat.Mix
variable {n r N : ℕ} {A : Mat r n} {v : Fin n → ℝ} (m : Mix A v)

theorem allSets :
    (2:ℝ)^m.J.card * (∑ s ∈ m.B, ∏ i ∈ s, m.h i) ≤ exp r := by
  let g (i : Fin n) : ℝ := if i ∈ m.J then 0 else 1
  let f (i : Fin n) : ℝ := (if i ∈ m.J then 2 else 1) * m.h i
  have gn (i) : 0 ≤ g i := by unfold g; split <;> norm_num
  have fn (i) : 0 ≤ f i := mul_nonneg (by split <;> norm_num) (m.hn i)
  have e : ∏ i, (f i + g i) ≤ exp r := by
    rw [← m.trace,exp_sum]
    refine prod_le_prod (fun i _ => add_nonneg (fn i) (gn i)) ?_
    intro i _
    apply le_trans _ (add_one_le_exp _)
    by_cases hi : i ∈ m.J
    · simp [f,g,hi,m.fixed i hi]; norm_num
    · simp [f,g,hi]
  apply le_trans _ e
  rw [prod_add,mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (s := m.B)
    (fun s _ => mem_powerset.mpr (subset_univ s))
    (fun s _ _ => mul_nonneg (prod_nonneg fun i _ => fn i) (prod_nonneg fun i _ => gn i)))
  apply sum_le_sum
  intro s hs
  have sub := m.common s hs
  have z : ∏ i ∈ univ \ s, g i = 1 := by
    exact prod_eq_one fun i hi => if_neg (mt (@sub i) (mem_sdiff.mp hi).2)
  rw [z,mul_one]
  unfold f
  rw [prod_mul_distrib,prod_ite_mem s m.J (fun _ => (2:ℝ)),inter_eq_right.mpr sub,prod_const]

theorem result (hv : ∀ i, 0 ≤ v i) (hd : 0 < (gram A v).det) (Q : ℝ) (hq : 0 ≤ Q)
    (M : Fin n → ℝ) (loc : ∀ i, 0 < m.h i → v i * (M i)^2 ≤ m.h i)
    (majorant : Q ≤ ∑ t ∈ m.B, m.P t * ∏ i ∈ t, M i) :
    (gram A v).det * Q^2 ≤ exp r := by
  let a := ∑ t ∈ m.B, m.P t * ∏ i ∈ t, M i
  have va : Q^2 ≤ ∑ s ∈ m.B, m.P s * (∏ i ∈ s, M i)^2 := by
    have t : 0 ≤ ∑ s ∈ m.B, m.P s *
        ((∏ i ∈ s, M i)^2 - 2*a*(∏ i ∈ s, M i) + a^2) := by
      apply sum_nonneg
      intro s hs
      exact mul_nonneg (m.nn _) (by nlinarith [sq_nonneg ((∏ i ∈ s, M i)-a)])
    simp only [mul_add,mul_sub,mul_left_comm (m.P _) (2*a),sum_add_distrib,sum_sub_distrib,
      ← sum_mul,← mul_sum,m.total] at t
    apply le_trans (pow_le_pow_left₀ hq majorant 2)
    unfold a at t
    linarith
  refine (mul_le_mul_of_nonneg_left va hd.le).trans (le_trans ?_ m.allSets)
  rw [mul_sum,mul_sum]
  apply sum_le_sum
  intro s hs
  rcases (m.nn s).eq_or_lt with z|ps
  · rw [← z,zero_mul,mul_zero]
    exact mul_nonneg (by positivity) (prod_nonneg fun i _ => m.hn _)
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right (m.weight s) (sq_nonneg _)).trans ?_
  rw [mul_assoc,← Finset.prod_pow,← prod_mul_distrib]
  refine mul_le_mul_of_nonneg_left (prod_le_prod (fun i _ =>
    mul_nonneg (hv i) (sq_nonneg _)) ?_) (by positivity)
  intro i hi
  apply loc
  refine lt_of_lt_of_le ?_ (single_le_sum (f := fun b => if i ∈ b then m.P b else 0)
    (fun b _ => by split; exact m.nn _; exact le_rfl) hs)
  simpa [hi]

end Mass.Flat.Mix

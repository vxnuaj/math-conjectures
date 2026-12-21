import Mass
import CountTriples

namespace Mass.Triples

/-- Arbitrarily large multiplicative losses, on a family of standard-form TU
systems. This compares the cubes, with an arbitrary integer factor before cubing. -/
theorem unbounded (m : ℕ) :
    ∃ k : ℕ, 0 < k ∧ (M k).IsTotallyUnimodular ∧
      rhs k 0 1 + rhs k 0 2 + rhs k 3 3 = (3:ℤ) • rhs k 1 2 ∧
      0 < countAt k 1 2 ∧
      (m * countAt k 1 2)^3 < countAt k 0 1 * countAt k 0 2 * countAt k 3 3 := by
  let k := 216*m^3 + 1
  have hk : 0 < k := Nat.succ_pos _
  refine ⟨k,hk,matrixTU k,tripleMean k,?_,?_⟩
  · rw [centerCount hk]; positivity
  rw [mul_pow,(gap hk).1,(gap hk).2,← mul_assoc]
  have a : (m:ℝ)^3 * 27 < (9/8:ℝ)^k := by
    rw [show (9/8:ℝ) = 1+1/8 by norm_num]
    refine lt_of_lt_of_le ?_ (one_add_mul_le_pow (by norm_num : (-2:ℝ) ≤ 1/8) k)
    unfold k
    push_cast
    linarith
  rw [div_pow,lt_div_iff₀ (by positivity)] at a
  exact_mod_cast a
end Mass.Triples

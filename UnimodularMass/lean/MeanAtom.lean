import BitMinimizer
noncomputable section
open Finset Real Polynomial
open scoped Polynomial
namespace Mass.Bits
variable {ι : Type} [Fintype ι] {k : ℕ} {p : ι → ℝ}

theorem reduce (hp : p ∈ slice ι k)
    (e : ∀ i j, 0 < p i → p i < 1 → 0 < p j → p j < 1 → p i = p j) :
    ∃ (m n : ℕ) (a : ℝ), n ≤ Fintype.card ι ∧ 0 ≤ a ∧ a ≤ 1 ∧
      (k:ℝ) = n*a + m ∧ bits p = X^m * bit a ^ n := by
  classical
  let S := univ.filter (fun i => 0 < p i ∧ p i < 1)
  let T := univ.filter (fun i => ¬(0 < p i ∧ p i < 1))
  let U := T.filter (fun i => p i = 1)
  have ex : ∃ a, 0 ≤ a ∧ a ≤ 1 ∧ ∀ i ∈ S, p i = a := by
    by_cases h : S.Nonempty
    · obtain ⟨j,hj⟩ := h
      obtain ⟨a,b⟩ := (mem_filter.mp hj).2
      exact ⟨_,a.le,b.le,fun i hi => e i j (mem_filter.mp hi).2.1 (mem_filter.mp hi).2.2 a b⟩
    exact ⟨0,le_rfl,zero_le_one,fun i hi => False.elim (h ⟨i,hi⟩)⟩
  obtain ⟨a,a0,a1,s⟩ := ex
  have z (i) (hi : i ∈ T) (hu : i ∉ U) : p i = 0 := by
    have ne : p i ≠ 1 := fun g => hu (mem_filter.mpr ⟨hi,g⟩)
    by_contra nz
    exact (mem_filter.mp hi).2 ⟨(show 0 ≤ p i from hp.1.1 _).lt_of_ne (Ne.symm nz),
      (show p i ≤ 1 from hp.1.2 _).lt_of_ne ne⟩
  refine ⟨U.card,S.card,a,card_le_univ _,a0,a1,?_,?_⟩
  · have m : ∑ i ∈ S, p i + ∑ i ∈ T, p i = k :=
      (sum_filter_add_sum_filter_not univ (fun i => 0 < p i ∧ p i < 1) p).trans hp.2
    rw [sum_congr rfl s,← sum_subset (filter_subset (fun i => p i = 1) T) z,
      sum_congr (rfl : U = U) (fun i hi => (mem_filter.mp hi).2)] at m
    simpa only [sum_const,nsmul_eq_mul,mul_one] using m.symm
  have d : bits p = (∏ i ∈ S, bit (p i)) * ∏ i ∈ T, bit (p i) :=
    (prod_filter_mul_prod_filter_not univ (fun i => 0 < p i ∧ p i < 1) _).symm
  have q : ∏ i ∈ T, bit (p i) = X^U.card := by
    rw [← prod_subset (filter_subset (fun i => p i = 1) T) (fun i hi hu => by simp [z i hi hu,bit]),
      prod_congr (rfl : U = U) (g := fun _ => X) (fun i hi => by
        simp [bit,(mem_filter.mp hi).2]),prod_const]
  rw [d,q,prod_congr (rfl : S = S) (g := fun _ => bit a) (fun i hi => by rw [s i hi]),
    prod_const,mul_comm]

theorem reducedBound {n m : ℕ} {a : ℝ} (a0 : 0 ≤ a) (a1 : a ≤ 1)
    (eq : (k:ℝ) = n*a + m) (N : ℕ) (hn : 0 < N) (ns : n ≤ N) :
    1 ≤ √(2*N) * ((X:ℝ[X])^m * bit a ^ n).coeff k := by
  have le : m ≤ k := by exact_mod_cast
    (show (m:ℝ) ≤ k from by rw [eq]; exact le_add_of_nonneg_left (by positivity))
  have lt : k ≤ n + m := by
    have u : (k:ℝ) ≤ n + (m:ℝ) := by
      rw [eq]
      exact add_le_add_left (mul_le_of_le_one_right (by positivity) a1) _
    exact_mod_cast u
  rw [coeff_X_pow_mul',if_pos le]
  by_cases z : n = 0
  · rw [show k-m = 0 by omega,z,pow_zero,coeff_one_zero,mul_one]
    exact one_le_sqrt.mpr (by
      have : (1:ℝ) ≤ N := by exact_mod_cast hn
      linarith)
  let i := k-m
  let j := n-i
  have e : i+j = n := by unfold j i; omega
  have pos : 0 < (i:ℝ)+j := by exact_mod_cast show 0 < i+j by omega
  have value : a = i / ((i:ℝ)+j) := by
    apply (eq_div_iff pos.ne').mpr
    have g : (i:ℝ) + j = n := by exact_mod_cast e
    rw [g,show (i:ℝ) = (k:ℝ)-m from Nat.cast_sub le]
    linarith
  rw [value,← e,bitMean i j (by omega)]
  have b := meanBound i j (by omega)
  have c : (i:ℝ)+j ≤ N := by exact_mod_cast (e.le.trans ns)
  have h := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left c (by norm_num : (0:ℝ) ≤ 2)) (sq_nonneg (mass i j))
  have sqb : 1 ≤ (√(2*(N:ℝ))*mass i j)^2 := by
    rw [mul_pow,sq_sqrt (by positivity)]
    exact b.trans h
  nlinarith [mul_nonneg (sqrt_nonneg (2*(N:ℝ))) (massNN i j)]

theorem meanAtom (hp : p ∈ slice ι k) {N : ℕ} (hn : 0 < N) (le : Fintype.card ι ≤ N) :
    1 ≤ √(2*N) * (bits p).coeff k := by
  obtain ⟨q,hq,m,mx⟩ := extremal hp
  obtain ⟨_,n,_,e,a,b,h,r⟩ := reduce hq (interiorEqual hq m mx)
  have s : (bits q).coeff k ≤ (bits p).coeff k := m hp
  rw [r] at s
  exact (reducedBound a b h N hn (e.trans le)).trans
    (mul_le_mul_of_nonneg_left s (sqrt_nonneg _))
end Mass.Bits

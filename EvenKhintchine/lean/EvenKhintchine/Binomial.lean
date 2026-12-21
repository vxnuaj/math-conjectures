import EvenKhintchine.Moment

noncomputable section
namespace EK
open Finset

def signs (n : ℕ) : Finset (Fin n) ≃ (Fin n → Bool) where
  toFun t i := decide (i ∉ t)
  invFun b := univ.filter fun i => b i = false
  left_inv t := by ext; simp
  right_inv b := by ext; simp

def countTerm (n : ℕ) (p : ℝ) (k : ℕ) : ℝ :=
  |((n:ℝ) - 2 * (k:ℝ)) / Real.sqrt n| ^ p

theorem binomial (n : ℕ) (p : ℝ) :
    moment (flat n) p =
    (∑ k ∈ range (n+1), (n.choose k : ℝ) * countTerm n p k) / 2^n := by
  have hv (t : Finset (Fin n)) : |value (flat n) (signs n t)| ^ p = countTerm n p #t := by
    have hh (i : Fin n) : sign (signs n t i) = 1-2*(if i ∈ t then (1:ℝ) else 0) := by
      by_cases h : i ∈ t <;> norm_num [sign, signs,h]
    unfold value flat countTerm
    simp_rw [hh]
    rw [← mul_sum, sum_sub_distrib, ← mul_sum, sum_boole]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      filter_mem_eq_inter, univ_inter]
    congr 2
    ring
  unfold moment
  rw [← Equiv.sum_comp (signs n)]
  simp_rw [hv]
  congr 1
  have ht (t : Finset (Fin n)) (_ : t ∈ univ) : #t ∈ range (n+1) :=
    mem_range.mpr (Nat.lt_succ_of_le (by simpa using card_le_univ t))
  rw [← sum_fiberwise_of_maps_to ht]
  apply sum_congr rfl
  intro k _
  have hs : (univ.filter fun t : Finset (Fin n) => #t = k) =
      powersetCard k (univ : Finset (Fin n)) := by ext; simp
  calc
    _ = ∑ _t ∈ powersetCard k (univ : Finset (Fin n)), countTerm n p k := by
      apply sum_congr hs
      intro t ht'
      have hc : #t = k := (mem_powersetCard.mp ht').2
      rw [hc]
    _ = _ := by rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]
end EK

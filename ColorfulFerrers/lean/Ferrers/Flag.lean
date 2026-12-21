import Ferrers.Comparison
open Finset Matrix
namespace Ferrers
variable {n : ℕ}

/-- Abel summation on initial segments. -/
theorem weighted_prefix (f : Fin n → ℝ)
    (hf : ∀ s : Finset (Fin n), (∀ i ∈ s, ∀ j, j ≤ i → j ∈ s) → 0 ≤ ∑ i ∈ s, f i)
    (s : Finset (Fin n)) (hs : ∀ i ∈ s, ∀ j, j ≤ i → j ∈ s)
    (c : Fin n → ℝ) (hc : Antitone c) (hp : ∀ i ∈ s, 0 ≤ c i) :
    0 ≤ ∑ i ∈ s, c i * f i := by
  induction s using Finset.strongInductionOn generalizing c with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl|hne
    · simp
    let k := s.max' hne
    have hk : k ∈ s := max'_mem s hne
    have le : ∀ i ∈ s, i ≤ k := fun i hi => le_max' s i hi
    have he : ∀ i ∈ s.erase k, ∀ j, j ≤ i → j ∈ s.erase k := by
      intro i hi j hji
      obtain ⟨ne,mem⟩ := mem_erase.mp hi
      exact mem_erase.mpr ⟨(lt_of_le_of_lt hji (lt_of_le_of_ne (le i mem) ne)).ne, hs i mem j hji⟩
    have h := ih _ (erase_ssubset hk) he (fun i => c i - c k)
      (fun i j h => by dsimp; linarith only [hc h])
      (fun i hi => sub_nonneg.mpr (hc (le i (mem_of_mem_erase hi))))
    have add := sum_erase_add s (fun i => (c i - c k) * f i) hk
    simp only [sub_self, zero_mul, add_zero] at add
    rw [add] at h
    simp_rw [sub_mul, sum_sub_distrib, ← mul_sum] at h
    exact (mul_nonneg (hp k hk) (hf s hs)).trans (sub_nonneg.mp h)

/-- Tight second moment forces the labelled diagonal form. -/
theorem square_rigidity (M : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ)
    (ord : Antitone b) (hb : ∀ i, 0 ≤ b i)
    (dom : Dominates (fun i => M i i) b)
    (eq : ∑ i, ∑ j, M i j ^ 2 = ∑ i, b i ^ 2) :
    M = Matrix.diagonal b := by
  classical
  have hm : ∑ i, ∑ j, (M i j - Matrix.diagonal b i j)^2 ≤ 0 := by
    have iden (i : Fin n) :
        (∑ j, (M i j - Matrix.diagonal b i j)^2) =
        (∑ j, M i j ^ 2) - b i ^ 2 - 2 * (b i * (M i i - b i)) := by
      rw [← sum_erase_add _ _ (mem_univ i), ← sum_erase_add univ (fun j => M i j ^ 2) (mem_univ i)]
      have same : (∑ j ∈ univ.erase i, (M i j - Matrix.diagonal b i j)^2) =
          ∑ j ∈ univ.erase i, M i j ^ 2 := by
        apply sum_congr rfl
        intro j hj
        simp [diagonal_apply_ne b (Ne.symm (mem_erase.mp hj).1)]
      rw [same, diagonal_apply_eq]
      ring
    simp_rw [iden, sum_sub_distrib, ← mul_sum, eq, sub_self]
    linarith only [dom b ord hb]
  have nn (i : Fin n) : 0 ≤ ∑ j, (M i j - Matrix.diagonal b i j)^2 :=
    sum_nonneg fun _ _ => sq_nonneg _
  have he := (sum_eq_zero_iff_of_nonneg (fun i _ => nn i)).mp
    (le_antisymm hm (sum_nonneg fun i _ => nn i))
  ext i j
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp
    ((sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp (he i (mem_univ i)) j (mem_univ j)))
end Ferrers

import BasisCap
noncomputable section
open Matrix Finset Real Filter
open scoped Matrix
namespace Mass.Flat
variable {n r : ℕ}

theorem detPeak {A : Mat r n} {p : Fin n → Law} {l u : Vec n}
    (tu : A.IsTotallyUnimodular) (h : SupportBox p l u)
    (hd : 0 < (gram A (fun i => (p i).variance)).det) (y : Vec r) :
    (gram A (fun i => (p i).variance)).det * mass A p y ^ 2 ≤ exp r := by
  let v := fun i => (p i).variance
  have hv (i) : 0 ≤ v i := (p i).vnn
  obtain ⟨m⟩ := chooseMix tu hv hd
  let k := fun i => times (2*m.h i)
  obtain ⟨N,hN,H⟩ := ((cap A h y m.J).and
    (eventually_all.mpr (fun i => evenMoment h i (k i)))).exists
  let g (i : Fin n) (a : R N) :=
    if i ∈ m.J then block (p i) a else (‖phi (p i) (l i) (u i) a‖^2) ^ k i
  let M (i) := (∑ a, g i a) / ((N+1:ℕ):ℝ)
  apply m.result hv hd _ (h.probNN A y) M
  · intro i hi
    by_cases e : i ∈ m.J
    · have E : M i = peak (p i) := by
        simp only [M,g,e,if_true,block,sum_ite_eq',mem_univ]
        exact mul_div_cancel_right₀ _ (by positivity)
      rw [E,m.fixed i e]
      exact peakSq _
    have E : M i = moment N (p i) (l i) (u i) (k i) := by simp only [M,g,e,if_false,moment]
    have low := timesHigh (by positivity : 0 < 2*m.h i) (m.light i e)
    rw [E]
    let L := moment N (p i) (l i) (u i) (k i)
    calc
      _ ≤ v i * L ^ 2 * (2*(k i:ℝ)*(2*m.h i)) :=
        le_mul_of_one_le_right (mul_nonneg (hv i) (sq_nonneg _)) low
      _ = L ^ 2 * (4*(k i:ℝ)*v i) * m.h i := by ring
      _ ≤ _ := mul_le_of_le_one_left hi.le (H i)
  apply le_of_mul_le_mul_left _ (show 0 < ((N+1:ℕ):ℝ)^r by positivity)
  rw [mul_sum]
  refine hN.trans (le_trans (sum_le_sum (g := fun t => ∑ s ∈ m.B, m.P s * ∏ i ∈ s, g i (freq A t i)) ?_) ?_)
  · intro t _
    refine m.average (fun i => cover m.J p l u i (freq A t i))
      (fun i => coverNN _ _ _ _ _ _) ?_ (fun i => g i (freq A t i)) ?_ ?_
    · intro i e; simp only [cover,if_neg e]; exact phiNorm h i _
    · intro i; have pn := (p i).nonneg 0 |>.trans (peakMajor _ _)
      unfold g block; split_ifs <;> positivity
    · intro i; unfold g cover; split <;> rfl
  rw [sum_comm]
  apply le_of_eq
  apply sum_congr rfl
  intro s hs
  rw [← mul_sum,gridBasis tu (m.bases_sub hs) g,mul_left_comm]
  congr 1
  simp only [M,prod_div_distrib,prod_const,
    (mem_powersetCard.mp (mem_filter.mp (m.bases_sub hs)).1).2]
  rw [mul_div_cancel₀ _ (by positivity)]

end Mass.Flat

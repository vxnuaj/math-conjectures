import IntervalFibers
noncomputable section
open Matrix Finset Real
open scoped Matrix
namespace Mass.Counting
variable {r n : ℕ} {A : Mat r n} {I : Fin n → Set ℤ}

theorem rankFinite (tu : A.IsTotallyUnimodular) (l u : Vec n) (b : Vec r)
    (Y : Finset (Vec r)) (p : Vec r → ℝ) (pos : ∀ y ∈ Y, 0 < p y)
    (norm : ∑ y ∈ Y, p y = 1) (mean : ∀ j, ∑ y ∈ Y, (y j:ℝ) * p y = (b j:ℝ))
    (ne : ∀ y ∈ Y, (fiber A (Icc l u) y).Nonempty) :
    0 < (fiber A (Icc l u) b).card ∧
    exp (∑ y ∈ Y, log ((fiber A (Icc l u) y).card:ℝ) * p y) ≤
      (2*√constant)^(liftA A).rank * (fiber A (Icc l u) b).card := by
  have s (i : Fin n) : Site (fun _ => 1) (l i) (u i) :=
    ⟨by intros; norm_num,by intros; norm_num⟩
  simpa [count,wt] using weightedRankJensen tu (w := fun _ _ => 1) s Y p pos norm mean ne

/-- Unbounded integer intervals, arbitrary countably supported integrable demands,
and no a priori summability hypothesis on the log counts. -/
theorem seriesJensen (tu : A.IsTotallyUnimodular) (box : ∀ i, (I i).OrdConnected)
    (p : Vec r → ℝ) (pos : ∀ y, 0 ≤ p y) (norm : HasSum p 1)
    (b : Vec r) (mean : ∀ j, HasSum (fun y => (y j:ℝ)*p y) (b j:ℝ))
    (ne : ∀ y, 0 < p y → (points A I y).Nonempty ∧ (points A I y).Finite) :
    (points A I b).Nonempty ∧ (points A I b).Finite ∧
    ∃ v, HasSum (fun y => log ((points A I y).ncard:ℝ)*p y) v ∧
      exp v ≤ (2*√constant)^(liftA A).rank * (points A I b).ncard := by
  have ex : ∃ y, 0 < p y := by
    by_contra! neg
    have h : p = 0 := funext fun y => le_antisymm (neg y) (pos y)
    have e := norm.tsum_eq
    simp [h] at e
  obtain ⟨y,hy⟩ := ex
  have fin := finiteAll box (ne y hy).2 (ne y hy).1
  let M := (2*√constant)^(liftA A).rank * (points A I b).ncard
  let g := fun y => log ((points A I y).ncard:ℝ)
  have ng (y) (hy : 0 < p y) : 0 ≤ g y := by
    have h := (Set.ncard_pos (fin y)).mpr (ne y hy).1
    exact log_nonneg (by exact_mod_cast h : (1:ℝ) ≤ (points A I y).ncard)
  have H : ∃ v ≤ (if 0 < M then log M else -1), HasSum (fun y => g y * p y) v := by
    apply finiteToSeries p g pos norm b mean ng
    intro T q sup tot m
    have t : T.Nonempty := by
      by_contra e
      simp [not_nonempty_iff_eq_empty.mp e] at tot
    obtain ⟨y,hy⟩ := t
    obtain ⟨l,u,_,eq⟩ := enclose box (insert b T) fin
      ⟨y,mem_insert_of_mem hy,(ne _ (sup _ hy).1).1⟩
    have ce (y) (hy : y ∈ insert b T) :
        (points A I y).ncard = (fiber A (Icc l u) y).card := by
      rw [← eq _ hy,Set.ncard_coe_finset]
    have nn (y) (hy : y ∈ T) : (fiber A (Icc l u) y).Nonempty := by
      obtain ⟨x,hx⟩ := (ne y (sup y hy).1).1
      rw [← eq y (mem_insert_of_mem hy)] at hx
      exact ⟨x,hx⟩
    have e := (rankFinite tu l u b T q (fun y hy => (sup y hy).2) tot m nn).2
    have a : exp (∑ y ∈ T, g y * q y) ≤ M := by
      unfold M
      rw [ce b (mem_insert_self _ _)]
      exact le_trans (le_of_eq (congrArg exp (sum_congr rfl fun y hy => by
        unfold g; rw [ce y (mem_insert_of_mem hy)]))) e
    rw [if_pos ((exp_pos _).trans_le a)]
    simpa only [log_exp] using log_le_log (exp_pos _) a
  obtain ⟨v,hv,sm⟩ := H
  have mp : 0 < M := by
    by_contra e
    rw [if_neg e] at hv
    have nv : 0 ≤ v := by
      rw [← sm.tsum_eq]
      apply tsum_nonneg
      intro y
      rcases (pos y).eq_or_lt with z|z
      · rw [← z,mul_zero]
      exact mul_nonneg (ng y z) z.le
    linarith
  rw [if_pos mp] at hv
  have bn : (points A I b).Nonempty := by
    by_contra e
    simp [M,Set.not_nonempty_iff_eq_empty.mp e] at mp
  exact ⟨bn,fin b,v,sm,(exp_le_exp.mpr hv).trans_eq (exp_log mp)⟩

end Mass.Counting

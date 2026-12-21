import BasisTransfer
noncomputable section
open Matrix Finset Real
open scoped Matrix
namespace Mass
variable {n r : ℕ} {A : Mat r n} {I : Fin n → Set ℤ} {a : ℝ}
open Counting

theorem countOnes {b : Vec r} (fin : (points A I b).Finite) :
    HasSum (Counting.term A I (fun _ _ => 1) b) ((points A I b).ncard:ℝ) := by
  classical
  rw [Set.ncard_eq_toFinset_card _ fin]
  have e : ∑ x ∈ fin.toFinset, Counting.term A I (fun _ _ => 1) b x =
      (fin.toFinset.card:ℝ) := by
    rw [sum_congr rfl (g := fun _ => (1:ℝ)) fun x hx => by
      simp [Counting.term,fin.mem_toFinset.mp hx,wt]]
    simp
  rw [← e]
  exact hasSum_sum_of_ne_finset_zero fun x hx =>
    if_neg (fun t => hx (fin.mem_toFinset.mpr t))

theorem cardinalityOfBalance (box : ∀ i, (I i).OrdConnected)
    (p : Vec r → ℝ) (pos : ∀ y, 0 ≤ p y) (norm : HasSum p 1)
    (b : Vec r) (mean : ∀ j, HasSum (fun y => (y j:ℝ)*p y) (b j:ℝ))
    (ub : uniformBalance A I b a)
    (ne : ∀ y, 0 < p y → (points A I y).Nonempty ∧ (points A I y).Finite) :
    (points A I b).Nonempty ∧ (points A I b).Finite ∧
    ∃ v, HasSum (fun y => log ((points A I y).ncard:ℝ)*p y) v ∧
      exp v ≤ exp a * (points A I b).ncard := by
  have ex : ∃ y, 0 < p y := by
    by_contra! neg
    have h : p = 0 := funext fun y => le_antisymm (neg y) (pos y)
    have e := norm.tsum_eq
    simp [h] at e
  obtain ⟨y,hy⟩ := ex
  have fin := finiteAll box (ne y hy).2 (ne y hy).1
  have s (i : Fin n) (l u : ℤ) (_ : Set.Icc l u ⊆ I i) :
      Site (fun _ => 1) l u := ⟨by intros; norm_num,by intros; norm_num⟩
  have c (z) (hz : 0 < p z) : 0 < ((points A I z).ncard:ℝ) := by
    exact_mod_cast (Set.ncard_pos (fin z)).mpr (ne z hz).1
  obtain ⟨bn,sm,h⟩ := transferBalance (w := fun _ _ => 1) box s p pos norm b mean ub
    (fun z => ((points A I z).ncard:ℝ)) (countOnes (fin b))
      (fun z hz => ⟨c z hz,countOnes (fin z)⟩)
  have total : Summable (fun z => log ((points A I z).ncard:ℝ)*p z) := by
    apply sm.congr
    intro z
    apply max_eq_left
    rcases (pos z).eq_or_lt with eq|lt
    · rw [← eq,mul_zero]
    have e : (1:ℝ) ≤ (points A I z).ncard := by
      exact_mod_cast (Set.ncard_pos (fin z)).mpr (ne z lt).1
    exact mul_nonneg (log_nonneg e) lt.le
  refine ⟨(Set.ncard_pos (fin b)).mp ?_,fin b,_,total.hasSum,h _ total.hasSum⟩
  exact_mod_cast bn

theorem UnimodularRows.jensen (h : UnimodularRows A)
    (box : ∀ i, (I i).OrdConnected)
    (p : Vec r → ℝ) (pos : ∀ y, 0 ≤ p y) (norm : HasSum p 1)
    (b : Vec r) (mean : ∀ j, HasSum (fun y => (y j:ℝ)*p y) (b j:ℝ))
    (ne : ∀ y, 0 < p y → (points A I y).Nonempty ∧ (points A I y).Finite) :
    (points A I b).Nonempty ∧ (points A I b).Finite ∧
    ∃ v, HasSum (fun y => log ((points A I y).ncard:ℝ)*p y) v ∧
      exp v ≤ min ((2*√constant)^r) ((2:ℝ)^(intervalDim A I b-1)) *
        (points A I b).ncard := by
  simpa only [expCombined,h.full] using
    cardinalityOfBalance box p pos norm b mean (h.uniform I b) ne

end Mass

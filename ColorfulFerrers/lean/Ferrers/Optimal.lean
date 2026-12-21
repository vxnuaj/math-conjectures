import Ferrers.Blocks
open Finset
noncomputable section
namespace Ferrers
variable (t : ℕ)
theorem stairs_edits (D : Fin (4*t) → Finset (Fin (4*t))) (hn : nested D) :
    (t : ℝ) ≤ edits (stairs t) D := by
  let F := univ.filter fun a => stairs t a ≠ D a
  have sub : range t ⊆ F.image (fun i => i.val/2) := by
    intro r hr
    have lt := mem_range.mp hr
    let a : Fin (4*t) := ⟨2*r,by omega⟩
    let b : Fin (4*t) := ⟨2*r+1,by omega⟩
    have ea : a.val = 2*r := rfl
    have eb : b.val = 2*r+1 := rfl
    have ab : a ≠ b := by omega
    by_cases h : stairs t a = D a
    · have k : stairs t b ≠ D b := by
        intro e
        have l := hn a b
        rw [← h,← e] at l
        rcases l with le|le
        · have x := stairs_cells t ab (by omega) (by omega)
          rw [sdiff_eq_empty_iff_subset.mpr le] at x
          simp at x
        · have x := stairs_cells t ab.symm (by omega) (by omega)
          rw [sdiff_eq_empty_iff_subset.mpr le] at x
          simp at x
      exact mem_image.mpr ⟨b,mem_filter.mpr ⟨mem_univ _,k⟩,by omega⟩
    exact mem_image.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,h⟩,by omega⟩
  have bound := (card_le_card sub).trans card_image_le
  rw [card_range] at bound
  have eq : (F.card : ℝ) = ∑ _ ∈ F, (1:ℝ) := by simp
  refine (show (t:ℝ) ≤ F.card from by exact_mod_cast bound).trans ?_
  rw [eq,edits]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ F) (fun _ _ _ => by positivity))
  apply sum_le_sum
  intro a ha
  have ne := (mem_filter.mp ha).2
  have p : 1 ≤ (stairs t a \ D a).card + (D a \ stairs t a).card := by
    by_contra! bad
    exact ne (Subset.antisymm
      (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega)))
      (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega))))
  exact_mod_cast p

theorem obstruction (ht : 0 < t) :
    (∀ a, (stairs t a).card < 4*t) ∧
    (∀ i, outdegree (stairs t) i < 4*t) ∧
    (∀ D, nested D → (t:ℝ) ≤ edits (stairs t) D) ∧
    Real.exp (-16 * (t / ((4*(t:ℝ))^4))) ≤ graphR (stairs t) := by
  have h : 0 < ((4*t : ℕ) : ℝ) := by positivity
  have sm (a b) : 2 * (stairs t a ∪ stairs t b).card ≤ 4*t := by
    have le := card_le_card (union_subset (stairs_small t a) (stairs_small t b))
    rw [half_size] at le;omega
  refine ⟨fun a => ?_,fun i => ?_,stairs_edits t,?_⟩
  · have l := sm a a
    rw [union_idempotent] at l;omega
  · have l : outdegree (stairs t) i ≤ (half t).card := by
      apply card_le_card
      intro a ha
      exact mem_filter.mpr ⟨mem_univ _,((stairs_mem _ _ _).mp (mem_filter.mp ha).2).1⟩
    rw [half_size] at l;omega
  have hn : 0 < (Fintype.card (Fin (4*t)) : ℝ) := by rw [Fintype.card_fin];exact h
  have few : 2*(half t).card ≤ Fintype.card (Fin (4*t)) := by
    rw [half_size,Fintype.card_fin];omega
  refine le_trans (Real.exp_le_exp.mpr ?_) (graph_reverse _ h hn (stairs_order t) sm
    _ few (stairs_empty t))
  apply mul_le_mul_of_nonpos_left _ (by norm_num)
  rw [eta,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat,← pow_add]
  exact div_le_div_of_nonneg_right (stairs_cross t) (by positivity)
end Ferrers

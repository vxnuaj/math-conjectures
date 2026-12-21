import Completion.Ordinary

/-! In the example each of the first t pairs contributes one
checkerboard, and the edit lower bound is attained. -/
noncomputable section
open Finset
open scoped Classical
namespace Ferrers.Bipartite
variable (t : ℕ)

theorem stairs_exact : crossings (stairs t) = t := by
  apply le_antisymm (stairs_cross t)
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 2)
  rw [← crossing_flip]
  have h : 2*(t:ℝ) = ∑ _ ∈ half t, (1:ℝ) := by simp [half_size]
  rw [h]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ (half t))
    (fun a _ _ => sum_nonneg fun b _ => by positivity))
  refine sum_le_sum fun a ha => ?_
  have h := (mem_filter.mp ha).2
  let b : Fin (4*t) := ⟨if a.val%2 = 0 then a.val+1 else a.val-1,by split <;> omega⟩
  have bval : b.val = if a.val%2 = 0 then a.val+1 else a.val-1 := rfl
  have e : b.val/2 = a.val/2 := by split at bval <;> omega
  have ne : a ≠ b := by split at bval <;> omega
  refine le_trans ?_ (single_le_sum (fun b _ => by positivity) (mem_univ b))
  simp [stairs_cells t ne e.symm h,stairs_cells t ne.symm e (by omega)]

theorem stairs_repair : ∃ D, nested D ∧ edits (stairs t) D = t := by
  let even := univ.filter (fun a : Fin (4*t) => a.val < 2*t ∧ a.val%2 = 0)
  let D := fun a => if a ∈ even then (stairs t a).erase a else stairs t a
  have mem (a i) : i ∈ D a ↔ a.val < 2*t ∧ (i.val/2 < a.val/2 ∨ i=a ∧ a.val%2 = 1) := by
    simp only [D,even,mem_filter,mem_univ,true_and]
    split <;> simp only [mem_erase,stairs_mem] <;> omega
  have card : even.card = t := by
    refine Eq.trans ?_ (card_range t)
    refine card_bij (fun a _ => a.val/2)
      (fun a h => mem_range.mpr (by have := (mem_filter.mp h).2;omega)) ?_ ?_
    · intro a h b k e
      have := (mem_filter.mp h).2
      have := (mem_filter.mp k).2
      omega
    intro i hi
    have lt := mem_range.mp hi
    exact ⟨⟨2*i,by omega⟩,mem_filter.mpr ⟨mem_univ _,by simp;omega⟩,by simp⟩
  refine ⟨D,?_,?_⟩
  · intro a b
    by_cases ha : a.val < 2*t
    · by_cases hb : b.val < 2*t
      · rcases le_total a b with l|l
        · left; intro i; rw [mem,mem]; omega
        right; intro i; rw [mem,mem]; omega
      right; intro i; rw [mem,mem]; omega
    left; intro i; rw [mem,mem]; omega
  have s : (t:ℝ) = ∑ a, if a ∈ even then (1:ℝ) else 0 := by simp [card]
  rw [edits,s]
  refine sum_congr rfl fun a _ => ?_
  by_cases h : a ∈ even
  · have ha : a ∈ stairs t a := (stairs_mem t a a).mpr ⟨(mem_filter.mp h).2.1,Or.inr rfl⟩
    have sub : stairs t a \ D a = {a} := by
      ext i
      by_cases e : i = a <;> simp [D,h,e,ha]
    rw [sub]
    simp [D,h,sdiff_eq_empty_iff_subset.mpr (erase_subset a (stairs t a))]
  simp [D,h]

theorem staircase_parameters (ht : 0 < t) :
    Live (staircase t) ∧ checkerboards (staircase t) = t ∧
    epsilon (staircase t) = (t:ℝ)/(4*(t:ℝ))^2 ∧
    0 < ferrersRatio (staircase t) ∧
    -Real.log (ferrersRatio (staircase t)) ≤ 16 * fraction (staircase t) ∧
    16 * fraction (staircase t) = 256 * epsilon (staircase t)^3 := by
  haveI : NeZero (4*t) := ⟨by omega⟩
  let e := Equiv.refl (Fin (4*t))
  have row : missingRows e e (staircase t) = stairs t := staircase_rows t
  have hc : checkerboards (staircase t) = t := by
    apply Nat.cast_injective (R := ℝ)
    rw [← checker_count e e,row,stairs_exact]
  have he : epsilon (staircase t) = (t:ℝ)/(4*(t:ℝ))^2 := by
    have ce (T : Finset (Fin (4*t) × Fin (4*t))) :
        cost (fun _ => 1) (fun _ => 1) (staircase t) T =
          edits (stairs t) (missingRows e e T) / (4*(t:ℝ))^2 := by
      rw [← edits_fraction e e,row,Fintype.card_fin,← sq,Nat.cast_mul,Nat.cast_ofNat]
    rw [← distance_one]
    apply le_antisymm
    · obtain ⟨D,hd,h⟩ := stairs_repair t
      have hn : NestedRows (allowed e e D) := (nested_missingRows e e _).mp (by simpa using hd)
      refine (distance_le _ _ _ _ hn).trans_eq ?_
      rw [ce,missingRows_allowed,h]
    obtain ⟨T,hn,h⟩ := distance_eq (fun _ => 1) (fun _ => 1) (staircase t)
    rw [h,ce]
    exact div_le_div_of_nonneg_right (stairs_edits t _ ((nested_missingRows e e _).mpr hn)) (sq_nonneg _)
  have low := (obstruction t ht).2.2.2
  rw [← row,graphR_eq] at low
  have p := (Real.exp_pos _).trans_le low
  refine ⟨staircase_live t ht,hc,he,p,?_,?_⟩
  · rw [fraction,hc,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat,← pow_add]
    have := (Real.le_log_iff_exp_le p).mpr low
    norm_num at this ⊢
    linarith only [this]
  rw [he,fraction,hc,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat]
  field_simp
  norm_num

end Ferrers.Bipartite

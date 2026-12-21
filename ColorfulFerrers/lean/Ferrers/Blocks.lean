import Ferrers.Sparse
open Finset
noncomputable section
namespace Ferrers
variable (t : ℕ)
def stairs (a : Fin (4*t)) : Finset (Fin (4*t)) :=
  univ.filter fun i => a.val < 2*t ∧ (i.val/2 < a.val/2 ∨ i = a)
def half := (univ : Finset (Fin (4*t))).filter fun a => a.val < 2*t

theorem stairs_mem (i a : Fin (4*t)) :
    i ∈ stairs t a ↔ a.val < 2*t ∧ (i.val/2 < a.val/2 ∨ i = a) := by simp [stairs]
theorem half_size : (half t).card = 2*t := by
  have h : (half t).image Fin.val = range (2*t) := by
    ext k
    simp only [half,mem_image,mem_filter,mem_univ,true_and,mem_range]
    constructor
    · rintro ⟨i,hi,rfl⟩;exact hi
    · intro hk
      exact ⟨⟨k,by omega⟩,hk,rfl⟩
  have e := congrArg Finset.card h
  rwa [card_image_of_injective _ Fin.val_injective,card_range] at e

theorem stairs_small (a : Fin (4*t)) : stairs t a ⊆ half t := by
  intro i hi
  obtain ⟨h,d⟩ := (stairs_mem t i a).mp hi
  simp [half];omega

theorem stairs_empty (a : Fin (4*t)) (h : a ∉ half t) : stairs t a = ∅ := by
  simp [half] at h
  ext;simp [stairs_mem,not_lt.mpr h]

theorem stairs_order : Antitone (outdegree (stairs t)) := by
  intro i j le
  unfold outdegree
  by_cases e : i.val/2 = j.val/2
  · have iff (x : Fin (4*t)) : j ∈ stairs t x ↔ i ∈ stairs t (Equiv.swap i j x) := by
      by_cases xi : x = i
      · subst x;rw [Equiv.swap_apply_left,stairs_mem,stairs_mem];omega
      by_cases xj : x = j
      · subst x;rw [Equiv.swap_apply_right,stairs_mem,stairs_mem];omega
      rw [Equiv.swap_apply_of_ne_of_ne xi xj,stairs_mem,stairs_mem];omega
    refine card_le_card_of_injOn (Equiv.swap i j) (fun x hx => ?_) (Equiv.swap i j).injective.injOn
    exact mem_filter.mpr ⟨mem_univ _,(iff x).mp (mem_filter.mp hx).2⟩
  apply card_le_card
  intro a ha
  simp only [mem_filter,mem_univ,true_and,stairs_mem] at ha ⊢
  omega

theorem stairs_cells {a b : Fin (4*t)} (ne : a ≠ b) (eq : a.val/2 = b.val/2)
    (ha : a.val < 2*t) : stairs t a \ stairs t b = {a} := by
  ext i
  simp only [mem_sdiff,stairs_mem,mem_singleton]
  omega

theorem stairs_cross : crossings (stairs t) ≤ t := by
  let f (a b : Fin (4*t)) := ((stairs t a \ stairs t b).card : ℝ) * (stairs t b \ stairs t a).card
  have eq (a b : Fin (4*t)) :
      f a b = if a.val < 2*t ∧ b.val/2 = a.val/2 ∧ b ≠ a then 1 else 0 := by
    split
    · rename_i h
      simp [f,stairs_cells t h.2.2.symm h.2.1.symm h.1,
        stairs_cells t h.2.2 h.2.1 (by omega)]
    · rename_i h
      have sub : stairs t a ⊆ stairs t b ∨ stairs t b ⊆ stairs t a := by
        by_cases u : a.val < 2*t
        · by_cases v : b.val < 2*t
          · rcases lt_or_ge (a.val/2) (b.val/2) with l|l
            · left;intro i;rw [stairs_mem,stairs_mem];omega
            right;intro i;rw [stairs_mem,stairs_mem];omega
          right;intro i;rw [stairs_mem,stairs_mem];omega
        left;intro i;rw [stairs_mem,stairs_mem];omega
      rcases sub with s|s
      · simp [f,sdiff_eq_empty_iff_subset.mpr s]
      · simp [f,sdiff_eq_empty_iff_subset.mpr s]
  have b (a) : ∑ j, f a j ≤ if a ∈ half t then (1:ℝ) else 0 := by
    by_cases h : a ∈ half t
    · rw [if_pos h]
      simp only [eq,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
      norm_cast
      apply card_le_one.mpr
      intro i hi j hj
      simp only [mem_filter] at hi hj
      omega
    · have ne : ¬a.val < 2*t := fun l => h (mem_filter.mpr ⟨mem_univ _,l⟩)
      simp [eq,h,ne]
  have h := sum_le_sum (s := univ) fun a _ => b a
  rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,half_size,nsmul_eq_mul,mul_one] at h
  have d : ∑ a, ∑ b, f a b = 2 * crossings (stairs t) := crossing_flip _
  rw [d,Nat.cast_mul,Nat.cast_ofNat] at h
  linarith
end Ferrers

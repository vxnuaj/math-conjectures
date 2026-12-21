import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
open Finset
open scoped BigOperators
namespace Covers
noncomputable section
open Classical

variable {X Y : Type} [DecidableEq X] (D : Y → Finset X)
  (U : Finset X) (c w : X → ℕ) (H : ℕ)
  (sub : ∀ y, D y ⊆ U) (cap : ∀ y, H ≤ ∑ x ∈ D y, w x)
  (hH : 0 < H)

include sub cap hH

lemma pick (s : Finset Y) (hn : 0 < s.card) :
    ∃ x ∈ U, 0 < (s.filter (fun y => x ∈ D y)).card ∧
      s.card * H * c x ≤ (s.filter (fun y => x ∈ D y)).card * ∑ a ∈ U, w a * c a := by
  let a := fun x => (s.filter (fun y => x ∈ D y)).card
  let W := ∑ x ∈ U, w x * c x
  have mass : s.card * H ≤ ∑ x ∈ U, a x * w x := by
    have hh : (∑ _ ∈ s, H) ≤ ∑ y ∈ s, ∑ x ∈ U, if x ∈ D y then w x else 0 := by
      refine sum_le_sum fun y _ => ?_
      rw [sum_ite_mem, inter_eq_right.mpr (sub y)]
      exact cap y
    rw [sum_comm] at hh
    simpa [← sum_filter, a] using hh
  by_contra no
  have step (x) (hx : x ∈ U) (h : 0 < a x) :
      a x * W < s.card * H * c x := lt_of_not_ge fun e => no ⟨x,hx,h,e⟩
  have pos : ∃ x ∈ U, 0 < a x * w x := by
    by_contra h
    have he : (∑ x ∈ U, a x * w x) = 0 :=
      sum_eq_zero fun x hx => Nat.eq_zero_of_not_pos fun h' => h ⟨x,hx,h'⟩
    exact (Nat.mul_pos hn hH).not_ge (mass.trans he.le)
  obtain ⟨x,hx,px⟩ := pos
  have contra : (∑ z ∈ U, a z * w z * W) < ∑ z ∈ U, s.card * H * (w z * c z) := by
    apply sum_lt_sum
    · intro z hz
      rw [mul_right_comm, mul_comm (w z), ← mul_assoc]
      by_cases h : 0 < a z
      · exact Nat.mul_le_mul_right _ (step z hz h).le
      · simp [Nat.eq_zero_of_not_pos h]
    · refine ⟨x,hx,?_⟩
      rw [mul_right_comm, mul_comm (w x), ← mul_assoc]
      exact Nat.mul_lt_mul_of_pos_right (step x hx (Nat.pos_of_mul_pos_right px))
        (Nat.pos_of_mul_pos_left px)
  rw [← sum_mul, ← mul_sum] at contra
  exact contra.not_ge (Nat.mul_le_mul_right W mass)

theorem roundCover (k : ℕ) (s : Finset Y) (hn : s.card ≤ 2 ^ k * 2) :
    ∃ P : Finset X, (∀ y ∈ s, ∃ x ∈ P, x ∈ D y) ∧
      2 ^ k * H * (∑ x ∈ P, c x) ≤ (k * 2 ^ k + s.card) * ∑ x ∈ U, w x * c x := by
  let W := ∑ x ∈ U, w x * c x
  induction k generalizing s with
  | _ =>
    induction s using Finset.strongInductionOn with
    | _ s ih =>
      by_cases emp : s = ∅
      · subst s
        exact ⟨∅, by simp, by simp⟩
      try
        rename_i k prev
        by_cases small : s.card ≤ 2 ^ k * 2
        · obtain ⟨P,hp,hc⟩ := prev s small
          refine ⟨P,hp,?_⟩
          rw [pow_succ, mul_right_comm (2^k), mul_right_comm _ 2, Nat.succ_mul, add_assoc]
          apply le_trans (Nat.mul_le_mul_right 2 hc)
          rw [mul_right_comm, add_mul, mul_assoc k]
          exact Nat.mul_le_mul_right _ (by omega)
      all_goals
        first
        | have large : 2 ^ (k+1) ≤ s.card := by rw [pow_succ]; omega
        | have large : 2 ^ 0 ≤ s.card := card_pos.mpr (nonempty_iff_ne_empty.mpr emp)
      all_goals
        obtain ⟨x,_,hx,price⟩ := pick D U c w H sub cap hH s (lt_of_lt_of_le (Nat.pow_pos (by decide)) large)
        let t := s.filter fun y => x ∉ D y
        have count : (s.filter fun y => x ∈ D y).card + t.card = s.card :=
          card_filter_add_card_filter_not _
        have lt : t ⊂ s := ssubset_iff_of_subset (filter_subset _ _) |>.mpr (by
          obtain ⟨y,hy⟩ := card_pos.mp hx
          exact ⟨y,(mem_filter.mp hy).1,fun h => (mem_filter.mp h).2 (mem_filter.mp hy).2⟩)
        obtain ⟨P,hp,hc⟩ := ih t lt ((card_le_card lt.1).trans hn)
        refine ⟨insert x P, ?_, ?_⟩
        · intro y hy
          by_cases h : x ∈ D y
          · exact ⟨x,mem_insert_self _ _,h⟩
          obtain ⟨z,hz,he⟩ := hp y (mem_filter.mpr ⟨hy,h⟩)
          exact ⟨z,mem_insert_of_mem hz,he⟩
        · have hcost : (∑ z ∈ insert x P, c z) ≤ c x + ∑ z ∈ P, c z := by
            by_cases h : x ∈ P
            · rw [insert_eq_of_mem h]; omega
            · rw [sum_insert h]
          refine (Nat.mul_le_mul_left _ hcost).trans ?_
          rw [mul_add]
          apply le_trans (Nat.add_le_add ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_right H large)).trans price) hc)
          rw [← add_mul, ← count, add_left_comm]

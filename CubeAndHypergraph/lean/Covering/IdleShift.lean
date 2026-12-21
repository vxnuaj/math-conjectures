import Covering.IdlePair
import Covering.Shift

/-! Average the total cost over all block shifts, preserving the
distinctness constraint when the alphabet will later be enlarged. -/
open Finset Classical
noncomputable section
namespace Cube.Idle

variable {I : Type} [Fintype I] [DecidableEq I] {q d l t L k e z : ℕ} [NeZero q]
    {g : Bool} {p u b : ℝ}

def affords (I : Type) [Fintype I] [DecidableEq I] (q d l t : ℕ) [NeZero q]
    (g : Bool) (p : ℝ) :=
  ∃ S : Finset (Cell I q), S ⊆ layer I q l ∧
    (∀ D : Finset I, D.card = d → ∀ x : I → Fin q, t ≤ (S ∩ hits g D x l).card) ∧
    (S.card:ℝ) ≤ p * (layer I q l).card

theorem affords.forget (h : affords I q d l t g p) : affordable I q d l t p := by
  obtain ⟨S,hS,hs,hc⟩ := h
  exact ⟨S,hS,fun D hd x => (hs D hd x).trans
    (card_le_card (inter_subset_inter (Subset.refl _) (hits_row ..))),hc⟩


lemma sum_group (I : Type) [Fintype I] [DecidableEq I] (q d l L : ℕ) [NeZero q] :
    ∑ k ∈ endpoints I L, (group I q d l L k).card ≤ (layer I q l).card * (L+d) := by
  unfold group
  simp_rw [card_filter]
  rw [sum_comm]
  apply le_trans _ (sum_const_nat (s := layer I q l) (f := fun _ => L+d) (by intros; rfl)).le
  apply sum_le_sum; intro P _
  rw [← card_filter]
  let a := (bottom (plain P)).card
  apply le_trans _ (show (Ico (a-d) (a+L)).card ≤ L+d by rw [Nat.card_Ico]; omega)
  apply card_le_card
  intro k hk
  obtain ⟨_,hh⟩ := mem_filter.mp hk
  obtain ⟨_,ha,hb⟩ := mem_filter.mp hh
  have hc := bottom_card (plain P)
  rw [mem_Ico]; unfold a; omega


theorem shift (hL : 0 < L) (hp : 0 ≤ p)
    (hh : ∀ k, ∃ S : Finset (Cell I q), S ⊆ group I q d l L k ∧
      (S.card:ℝ) ≤ p * (group I q d l L k).card ∧
      ∀ D : Finset I, D.card = d → ∀ x : I → Fin q, (base D (collapse ∘ x)).card ≤ k →
        k < (base D (collapse ∘ x)).card + L → t ≤ (S ∩ hits g D x l).card) :
    affords I q d l t g ((1 + (d:ℝ)/L)*p) := by
  choose S hs hc he using hh
  let E := endpoints I L
  let F := fun i => E.filter (fun k => k%L = i)
  let c := (1 + (d:ℝ)/L)*p*(layer I q l).card
  have hb : (∑ i ∈ range L, ∑ k ∈ F i, ((S k).card:ℝ)) ≤ ∑ _ ∈ range L, c := by
    have hx : ∀ k ∈ E, k%L ∈ range L := fun k _ => mem_range.mpr (Nat.mod_lt k hL)
    rw [sum_fiberwise_of_maps_to hx,sum_const,nsmul_eq_mul,card_range]
    apply (sum_le_sum fun k _ => hc k).trans
    rw [← mul_sum,← Nat.cast_sum]
    apply le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (sum_group ..)) hp)
    have hpos : (0:ℝ) < L := Nat.cast_pos.mpr hL
    push_cast; unfold c; field_simp; exact le_rfl
  obtain ⟨i,hi,hi'⟩ := exists_le_of_sum_le (nonempty_range_iff.mpr hL.ne') hb
  refine ⟨(F i).biUnion S,?_,?_,?_⟩
  · intro P hp'
    obtain ⟨k,_,hk⟩ := mem_biUnion.mp hp'
    exact (mem_filter.mp (hs k hk)).1
  · intro D hd x
    obtain ⟨k,hk,hm,h1,h2⟩ := endpoint (card_le_univ (base D (collapse ∘ x))) (mem_range.mp hi)
    exact (he k D hd x h1 h2).trans (card_le_card fun P hp' =>
      mem_inter.mpr ⟨mem_biUnion.mpr ⟨k,mem_filter.mpr ⟨hk,hm⟩,(mem_inter.mp hp').1⟩,
        (mem_inter.mp hp').2⟩)
  apply le_trans _ hi'
  rw [← Nat.cast_sum]
  exact Nat.cast_le.mpr card_biUnion_le


theorem assemble (hL : 0 < L)
    (h : demand I q d l t (width q d L z) e g false u p)
    (h' : demand I q d l t (width q d L e) e g true u b) :
    affords I q d l t g ((1 + (d:ℝ)/L)*price p b z e) := by
  have hp := h.1
  have hb := h'.1
  exact shift hL (by unfold price; positivity) (fun k => block k h h')

end Cube.Idle

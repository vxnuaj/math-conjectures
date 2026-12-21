import Covering.TripleBound
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Finset.Union
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Fin

/-! The local nine-point construction. At most six pairs of Fano points
can lie in the same triple of a partition. -/
open Finset
namespace Covers.Product.Triangle

def sevenPts : Finset (Fin 9) := {0,1,2,3,4,5,6}

def lines : Finset (Finset (Fin 9)) :=
  {{0,1,2},{0,3,4},{0,5,6},{1,3,5},{1,4,6},{2,3,6},{2,4,5}}

theorem linear :
    lines.card = 7 ∧ (∀ l ∈ lines, l ⊆ sevenPts ∧ l.card = 3) ∧
    ∀ l ∈ lines, ∀ k ∈ lines, l ≠ k → (l ∩ k).card ≤ 1 := by decide +kernel

def blocked (s : Finset (Fin 9)) := lines.filter fun l => 2 ≤ (s ∩ l).card

lemma blocked_count (s) : (blocked s).card ≤ (s ∩ sevenPts).card.choose 2 := by
  have pairs : ∀ l : ↥(blocked s), ∃ p, p ⊆ s ∩ l.val ∧ p.card = 2 := by
    intro l
    obtain ⟨p,hp⟩ := powersetCard_nonempty.mpr (mem_filter.mp l.property).2
    exact ⟨p,mem_powersetCard.mp hp⟩
  choose p hp using pairs
  let U := (s ∩ sevenPts).powersetCard 2
  let b : ↥(blocked s) → ↥U := fun l =>
    ⟨p l,mem_powersetCard.mpr ⟨(hp l).1.trans (inter_subset_inter (Subset.refl _)
      (linear.2.1 _ (mem_filter.mp l.property).1).1),(hp l).2⟩⟩
  have inj : Function.Injective b := by
    intro l k h
    apply Subtype.ext
    by_contra ne
    have eq : p l = p k := congrArg Subtype.val h
    have small := linear.2.2 _ (mem_filter.mp l.property).1 _ (mem_filter.mp k.property).1 ne
    have sub : p l ⊆ l.val ∩ k.val := subset_inter ((hp l).1.trans inter_subset_right)
      (by rw [eq]; exact (hp k).1.trans inter_subset_right)
    have z := card_le_card sub
    rw [(hp l).2] at z
    omega
  have c := Fintype.card_le_of_injective _ inj
  simpa only [Fintype.card_coe,U,card_powersetCard] using c

lemma disperse {V : Type} [DecidableEq V] (U : Finset V) (f : Fin 3 → Finset V)
    (hd : ∀ i j, i ≠ j → Disjoint (f i) (f j)) :
    (f 0 ∩ U).card + (f 1 ∩ U).card + (f 2 ∩ U).card ≤ U.card := by
  have d (i j) (ne : i ≠ j) : Disjoint (f i ∩ U) (f j ∩ U) :=
    disjoint_of_subset_left inter_subset_left (disjoint_of_subset_right inter_subset_left
      (hd i j ne))
  rw [← card_union_of_disjoint (d 0 1 (by decide)),
    ← card_union_of_disjoint (disjoint_union_left.mpr
      ⟨d 0 2 (by decide),d 1 2 (by decide)⟩)]
  exact card_le_card (union_subset (union_subset inter_subset_right inter_subset_right)
    inter_subset_right)

lemma six_pairs (x y z : ℕ) (hx : x ≤ 3) (hy : y ≤ 3) (hz : z ≤ 3) (s : x+y+z ≤ 7) :
    x.choose 2 + y.choose 2 + z.choose 2 ≤ 6 := by
  have b (n : ℕ) (h : n ≤ 3) : n.choose 2 ≤ n ∧ (n.choose 2 = n → n % 3 = 0) := by
    have e : ∀ k ≤ 3, Nat.choose k 2 ≤ k ∧ (Nat.choose k 2 = k → k % 3 = 0) := by decide
    exact e n h
  have := b x hx
  have := b y hy
  have := b z hz
  omega

theorem fano_hits : solves univ (lines.image (fun l => lᶜ)) 3 := by
  intro f hf hd
  have small (l : Finset (Fin 9)) (i : Fin 3) : (f i ∩ l).card ≤ 3 :=
    (card_le_card inter_subset_left).trans_eq (mem_powersetCard.mp (hf i)).2
  have r := disperse sevenPts f hd
  rw [show sevenPts.card = 7 by decide] at r
  have six := six_pairs _ _ _ (small _ 0) (small _ 1) (small _ 2) r
  let B := blocked (f 0) ∪ blocked (f 1) ∪ blocked (f 2)
  have c : B.card < lines.card := by
    apply lt_of_le_of_lt (card_union_le _ _)
    rw [linear.1]
    have := card_union_le (blocked (f 0)) (blocked (f 1))
    have := blocked_count (f 0)
    have := blocked_count (f 1)
    have := blocked_count (f 2)
    omega
  obtain ⟨l,hl,hb⟩ := not_subset.mp (mt card_le_card c.not_ge)
  have lo (i) : (f i ∩ l).card ≤ 1 := by
    by_contra! big
    have a : l ∈ blocked (f i) := mem_filter.mpr ⟨hl,big⟩
    apply hb
    have e : i = (0:Fin 3) ∨ i = 1 ∨ i = 2 := by omega
    simp only [B,mem_union]
    rcases e with rfl|rfl|rfl <;> tauto
  have e : f 0 ∪ f 1 ∪ f 2 = univ := by
    apply eq_univ_of_card
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hd 0 2 (by decide),hd 1 2 (by decide)⟩),
      card_union_of_disjoint (hd 0 1 (by decide))]
    simp [(mem_powersetCard.mp (hf 0)).2,(mem_powersetCard.mp (hf 1)).2,
      (mem_powersetCard.mp (hf 2)).2]
  have ce : (f 0 ∩ l).card + (f 1 ∩ l).card + (f 2 ∩ l).card = 3 := by
    have d (i j) (ne : i ≠ j) : Disjoint (f i ∩ l) (f j ∩ l) :=
      disjoint_of_subset_left inter_subset_left (disjoint_of_subset_right inter_subset_left
        (hd i j ne))
    rw [← card_union_of_disjoint (d 0 1 (by decide)), ← card_union_of_disjoint
      (disjoint_union_left.mpr ⟨d 0 2 (by decide),d 1 2 (by decide)⟩)]
    rw [inter_comm,inter_comm (f 1),inter_comm (f 2),← inter_union_distrib_left,
      ← inter_union_distrib_left,e, inter_univ,(linear.2.1 l hl).2]
  refine ⟨lᶜ,mem_image_of_mem _ hl,fun i => ?_⟩
  have cl : (f i ∩ l).card = 1 := by
    have := lo 0
    have := lo 1
    have := lo 2
    have e' : i = (0:Fin 3) ∨ i = 1 ∨ i = 2 := by omega
    rcases e' with rfl|rfl|rfl <;> omega
  have eq : f i ∩ lᶜ = f i \ l := by ext; simp
  have c := card_sdiff_add_card_inter (f i) l
  rw [eq]
  rw [cl,(mem_powersetCard.mp (hf i)).2] at c
  omega

theorem exact_nine :
    lower 9 3 7 ∧ ∃ H : Finset (Finset (Fin 9)), H ⊆ univ.powersetCard 6 ∧
      solves univ H 3 ∧ H.card = 7 := by
  refine ⟨nine_seven,lines.image (fun l => lᶜ),?_, fano_hits,?_⟩
  · intro a ha
    obtain ⟨l,hl,rfl⟩ := mem_image.mp ha
    exact mem_powersetCard.mpr ⟨subset_univ _,by rw [card_compl,(linear.2.1 l hl).2]; decide⟩
  rw [card_image_of_injective _ (by intro a b h; simpa using congrArg Compl.compl h),linear.1]

end Covers.Product.Triangle

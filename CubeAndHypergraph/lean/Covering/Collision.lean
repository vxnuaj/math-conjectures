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

variable {I C : Type} [Fintype I] [DecidableEq I] [DecidableEq C]
variable {E : I → Type} [∀ i, Fintype (E i)] [∀ i, Nonempty (E i)]

def defect (a : Multiset C) := a.card - a.toFinset.card

def weight (B : ℕ) (a : Multiset C) := B ^ defect a

def images (A : ∀ i, E i → Multiset C) (s : Finset I) :=
  univ.image fun f : (∀ i, E i) => ∑ i ∈ s, A i (f i)

omit [∀ i, Nonempty (E i)] in
lemma extend {A : ∀ i, E i → Multiset C} {s : Finset I} {i : I}
    (hi : i ∉ s) {b : Multiset C} (hb : b ∈ images A s)
    {a : Multiset C} (ha : a ∈ univ.image (A i)) :
    a + b ∈ images A (insert i s) := by
  obtain ⟨x, _, rfl⟩ := mem_image.mp ha
  obtain ⟨f, _, rfl⟩ := mem_image.mp hb
  refine mem_image.mpr ⟨Function.update f i x, mem_univ _, ?_⟩
  rw [sum_insert hi, Function.update_self]
  exact congrArg _ (sum_congr rfl fun j hj => by
    rw [Function.update_of_ne (show j ≠ i from fun h => hi (h ▸ hj))])

lemma boost {B : ℕ} (hB : 1 ≤ B) (s t : Finset (Multiset C))
    (a : Multiset C) (ha : 0 < defect a) (h : ∀ b ∈ s, a + b ∈ t) :
    B * ∑ b ∈ s, weight B b ≤ ∑ c ∈ t, weight B c := by
  rw [mul_sum]
  apply le_trans _ (sum_le_sum_of_subset (f := weight B)
    (show s.image (a + ·) ⊆ t by
      intro x hx
      obtain ⟨b, hb, rfl⟩ := mem_image.mp hx
      exact h b hb))
  rw [sum_image (fun _ _ _ _ h => add_left_cancel h)]
  refine sum_le_sum fun b _ => ?_
  unfold weight
  rw [← pow_succ']
  apply Nat.pow_le_pow_right hB
  have u := card_union_le a.toFinset b.toFinset
  have v := Multiset.toFinset_card_le b
  unfold defect at *
  rw [Multiset.card_add, Multiset.toFinset_add]
  omega

theorem collision (A : ∀ i, E i → Multiset C) (h : I → ℕ) (B : ℕ)
    (hb : 1 ≤ B) (hs : ∀ i, h i ≤ B) (hp : ∀ i j, i ≠ j → h i * h j ≤ B)
    (proper : ∀ i, (∀ x, (A i x).Nodup) → h i ≤ (univ.image (A i)).card)
    (s : Finset I) :
    ∏ i ∈ s, h i ≤ ∑ a ∈ images A s, weight B a := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · have h0 : images A ∅ = {0} := by
        ext a
        simp [images, eq_comm]
      simp [h0, weight, defect]
    let t := s.erase i
    have hit : i ∉ t := notMem_erase _ _
    have eq : insert i t = s := insert_erase hi
    have lt : t ⊂ s := erase_ssubset hi
    rw [← eq, prod_insert hit]
    by_cases bad : ∃ x, ¬(A i x).Nodup
    · obtain ⟨x,hx⟩ := bad
      refine (Nat.mul_le_mul (hs i) (ih t lt)).trans (boost hb _ _ (A i x) ?_
        fun _ hy => extend hit hy (mem_image_of_mem _ (mem_univ x)))
      have := Multiset.toFinset_card_le (A i x)
      rw [← Multiset.toFinset_card_eq_card_iff_nodup] at hx
      unfold defect
      omega
    by_cases pair : ∃ j ∈ t, ∃ x y c, c ∈ A i x ∧ c ∈ A j y
    · obtain ⟨j,hj,x,y,c,hc,hd⟩ := pair
      have lj := erase_ssubset hj
      have ne : i ≠ j := fun e => hit (e.symm ▸ hj)
      rw [← mul_prod_erase t h hj, ← mul_assoc]
      refine (Nat.mul_le_mul (hp i j ne) (ih _ (lt_of_lt_of_le lj lt.1))).trans
        (boost hb _ _ (A i x + A j y) ?_ ?_)
      · have pos : 0 < ((A i x).toFinset ∩ (A j y).toFinset).card :=
          card_pos.mpr ⟨c, mem_inter.mpr ⟨Multiset.mem_toFinset.mpr hc, Multiset.mem_toFinset.mpr hd⟩⟩
        have := card_union_add_card_inter (A i x).toFinset (A j y).toFinset
        have := Multiset.toFinset_card_le (A i x)
        have := Multiset.toFinset_card_le (A j y)
        unfold defect
        rw [Multiset.card_add, Multiset.toFinset_add]
        omega
      · intro b hmem
        have he := extend (notMem_erase j t) hmem (mem_image_of_mem (A j) (mem_univ y))
        rw [insert_erase hj] at he
        rw [add_assoc]
        exact extend hit he (mem_image_of_mem _ (mem_univ x))
    let P := fun c => ∃ x, c ∈ A i x
    let U := (univ.image (A i)) ×ˢ images A t
    let f := fun p : Multiset C × Multiset C => p.1 + p.2
    have recover : ∀ p ∈ U, (f p).filter P = p.1 := by
      rintro ⟨a,b⟩ hu
      obtain ⟨ha,ha'⟩ := mem_product.mp hu
      change (a+b).filter P = a
      obtain ⟨x,_,rfl⟩ := mem_image.mp ha
      obtain ⟨g,_,rfl⟩ := mem_image.mp ha'
      rw [Multiset.filter_add, Multiset.filter_eq_self.mpr (fun _ hm => ⟨x,hm⟩),
        Multiset.filter_eq_nil.mpr, add_zero]
      intro c hm he
      obtain ⟨z,hz⟩ := he
      obtain ⟨j,hj,hc⟩ := Multiset.mem_sum.mp hm
      exact pair ⟨j,hj,z,g j,c,hz,hc⟩
    have inj : Set.InjOn f ↑U := by
      intro p hp q hq e
      have e1 : p.1 = q.1 := by rw [← recover p hp, e, recover q hq]
      unfold f at e
      rw [e1] at e
      exact Prod.ext e1 (add_left_cancel e)
    have sub : U.image f ⊆ images A (insert i t) := by
      intro a ha
      obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
      exact extend hit (mem_product.mp hp).2 (mem_product.mp hp).1
    refine (Nat.mul_le_mul (proper i (by simpa using bad)) (ih t lt)).trans
      (le_trans ?_ (sum_le_sum_of_subset sub))
    rw [sum_image inj, sum_product]
    have sm : ∀ n m : ℕ, n • m = n * m := by intros; rfl
    rw [← sm, ← sum_const]
    apply sum_le_sum
    intro a _
    apply sum_le_sum
    intro b _
    apply Nat.pow_le_pow_right hb
    change defect b ≤ defect (a+b)
    have := card_union_le a.toFinset b.toFinset
    have := Multiset.toFinset_card_le a
    unfold defect
    rw [Multiset.card_add, Multiset.toFinset_add]
    omega

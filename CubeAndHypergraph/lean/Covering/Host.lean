import Covering.Collision
import Covering.Greedy
open Finset
namespace Covers
noncomputable section
open Classical

variable {V C : Type} [DecidableEq V] [Fintype V] [DecidableEq C] [Fintype C]

omit [Fintype C] in
lemma stepWeight (B : ℕ) (a : Multiset C) (x : C) :
    weight B (x ::ₘ a) ≤ weight B a + if x ∈ a.toFinset then B * weight B a else 0 := by
  unfold weight defect
  rw [Multiset.card_cons, Multiset.toFinset_cons]
  split
  next h =>
    rw [insert_eq_of_mem h]
    have := a.toFinset_card_le
    rw [show a.card + 1 - a.toFinset.card = a.card - a.toFinset.card + 1 by omega, pow_succ']
    omega
  next h => rw [card_insert_of_notMem h]; simp

def mass (B : ℕ) (a : Multiset V) (C : Type) [Fintype C] [DecidableEq C] :=
  ∑ f : V → C, weight B (a.map f)

lemma increment (B : ℕ) (a : Multiset V) (x : V) (hx : x ∉ a) :
    Fintype.card C * mass B (x ::ₘ a) C ≤
    (Fintype.card C + B * a.card) * mass B a C := by
  let flip : ((V → C) × C) → ((V → C) × C) :=
    fun p => (Function.update p.1 x p.2, p.1 x)
  have inv : Function.Involutive flip := by
    rintro ⟨f,c⟩
    simp [flip]
  let g : ((V → C) × C) → ℕ := fun p => weight B ((x ::ₘ a).map p.1)
  let h : ((V → C) × C) → ℕ := fun p => weight B (p.2 ::ₘ a.map p.1)
  have eq : ∑ p, g p = ∑ p, h p := by
    refine Fintype.sum_bijective flip inv.bijective _ _ ?_
    rintro ⟨f,c⟩
    have e : a.map (Function.update f x c) = a.map f :=
      Multiset.map_congr rfl fun z hz => Function.update_of_ne (show z ≠ x from fun he => hx (he ▸ hz)) _ _
    simp [g,h,flip,e]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at eq
  have key : Fintype.card C * mass B (x ::ₘ a) C = ∑ f : V → C, ∑ c : C, weight B (c ::ₘ a.map f) := by
    simpa [mass,g,h,mul_sum] using eq
  rw [key]
  unfold mass
  rw [mul_sum]
  refine sum_le_sum fun f _ => (sum_le_sum fun c _ => stepWeight B (a.map f) c).trans ?_
  rw [sum_add_distrib, sum_ite_mem, univ_inter, sum_const_nat (m := weight B (a.map f)) (by intros; rfl),
      sum_const_nat (m := B * weight B (a.map f)) (by intros; rfl), card_univ, add_mul]
  have hcard := (a.map f).toFinset_card_le
  rw [Multiset.card_map] at hcard
  rw [← mul_assoc, mul_comm _ B]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left B hcard)) _

lemma pairWeight (B : ℕ) (a : Multiset V) (ha : a.Nodup)
    (hm : B * a.card ^ 2 ≤ Fintype.card C) (hm' : 0 < Fintype.card C) :
    Fintype.card C * mass B a C ≤ (Fintype.card C + B * a.card ^ 2) * Fintype.card (V → C) ∧
      mass B a C ≤ 2 * Fintype.card (V → C) := by
  let m := Fintype.card C
  let N := Fintype.card (V → C)
  suffices ∀ b : Multiset V, b.Nodup → B * b.card ^ 2 ≤ m →
      m * mass B b C ≤ (m + B * b.card ^ 2) * N ∧ mass B b C ≤ 2 * N from
    this a ha hm
  intro b
  induction b using Multiset.induction_on with
  | empty => simp [mass,weight,defect,N]; omega
  | @cons x b ih =>
    intro nod bd
    rw [Multiset.card_cons] at bd
    obtain ⟨hx,hb⟩ := Multiset.nodup_cons.mp nod
    have ar : (b.card+1)^2 = b.card^2 + b.card*2 + 1 := by
      rw [pow_two, pow_two, add_mul, mul_add, one_mul, mul_one]; omega
    have small : B * b.card ^ 2 ≤ m := by
      rw [ar, mul_add, mul_add] at bd; omega
    obtain ⟨u,v⟩ := ih hb small
    have key : m * mass B (x ::ₘ b) C ≤ (m + B * (b.card+1)^2) * N := by
      apply (increment (C := C) B b x hx).trans
      rw [add_mul]
      apply (Nat.add_le_add u (Nat.mul_le_mul_left _ v)).trans
      rw [← mul_assoc (B * b.card), ← add_mul, ar, mul_add, mul_add, ← mul_assoc B]
      exact Nat.mul_le_mul_right _ (by omega)
    rw [Multiset.card_cons]
    refine ⟨key, Nat.le_of_mul_le_mul_left (key.trans ?_) hm'⟩
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)

lemma meanWeight (B : ℕ) (a : Multiset V) (ha : a.Nodup)
    (hm : B * a.card ^ 2 ≤ Fintype.card C) (hm' : 0 < Fintype.card C) :
    mass B a C ≤ 2 * Fintype.card (V → C) := by
  exact (pairWeight B a ha hm hm').2

theorem cheapColor (B : ℕ) (T : Finset (Multiset V))
    (hT : ∀ a ∈ T, a.Nodup ∧ B * a.card ^ 2 ≤ Fintype.card C)
    (hm : 0 < Fintype.card C) :
    ∃ f : V → C, (∑ a ∈ T, weight B (a.map f)) ≤ 2 * T.card := by
  haveI := Fintype.card_pos_iff.mp hm
  by_contra h
  have hlt : (∑ _ : V → C, 2 * T.card) < ∑ f : V → C, ∑ a ∈ T, weight B (a.map f) :=
    sum_lt_sum_of_nonempty univ_nonempty fun f _ => lt_of_not_ge fun he => h ⟨f,he⟩
  rw [sum_comm] at hlt
  have le : (∑ a ∈ T, mass B a C) ≤ ∑ _ ∈ T, 2 * Fintype.card (V → C) :=
    sum_le_sum fun a ha => meanWeight B a (hT a ha).1 (hT a ha).2 hm
  apply hlt.not_ge
  apply le.trans
  simp [mul_comm, mul_left_comm]

variable {Y : Type} [Fintype Y]

theorem transfer (B H k : ℕ) (T : Finset (Multiset V))
    (hT : ∀ a ∈ T, a.Nodup ∧ B * a.card ^ 2 ≤ Fintype.card C)
    (hm : 0 < Fintype.card C) (hH : 0 < H)
    (D : Y → Finset (Multiset C)) (cap : ∀ y, H ≤ ∑ x ∈ D y, weight B x)
    (size : Fintype.card Y ≤ 2 ^ k) :
    ∃ (f : V → C) (P : Finset (Multiset C)), (∀ y, ∃ x ∈ P, x ∈ D y) ∧
      H * (T.filter (fun a => a.map f ∈ P)).card ≤ (k+1)*2*T.card := by
  obtain ⟨f,hf⟩ := cheapColor B T hT hm
  let g := fun a : Multiset V => a.map f
  let c := fun x => (T.filter fun a => g a = x).card
  let U := (univ.biUnion D) ∪ T.image g
  have sub : ∀ y, D y ⊆ U := fun y a ha =>
    mem_union_left _ (mem_biUnion.mpr ⟨y,mem_univ _,ha⟩)
  have cost : ∑ x ∈ U, weight B x * c x ≤ 2 * T.card := by
    have maps : ∀ a ∈ T, g a ∈ U := fun a ha => mem_union_right _ (mem_image_of_mem _ ha)
    apply le_trans _ hf
    rw [← sum_fiberwise_of_maps_to maps (fun a => weight B (g a))]
    refine sum_le_sum fun x _ => ?_
    rw [mul_comm]
    exact (sum_const_nat (s := T.filter fun a => g a = x)
      (fun a ha => congrArg (weight B) (mem_filter.mp ha).2)).ge
  obtain ⟨P,hp,hc⟩ := roundCover D U c (weight B) H sub cap hH k univ (by rw [card_univ]; omega)
  refine ⟨f,P,fun y => hp y (mem_univ _),?_⟩
  have pay : (T.filter fun a => g a ∈ P).card ≤ ∑ x ∈ P, c x := by
    have maps : ∀ a ∈ T.filter (fun a => g a ∈ P), g a ∈ P := fun a ha => (mem_filter.mp ha).2
    have q := sum_fiberwise_of_maps_to maps (fun _ => (1:ℕ))
    simp at q
    rw [← q]
    exact sum_le_sum fun x _ => card_le_card (filter_subset_filter _ (filter_subset _ _))
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (a := 2) (n := k) (by decide))
  rw [← mul_assoc]
  refine (Nat.mul_le_mul_left _ pay).trans (hc.trans ?_)
  rw [card_univ]
  apply (Nat.mul_le_mul (Nat.add_le_add_left size (k*2^k)) cost).trans
  rw [← Nat.succ_mul]
  exact le_of_eq (by rw [Nat.succ_eq_add_one]; ac_rfl)

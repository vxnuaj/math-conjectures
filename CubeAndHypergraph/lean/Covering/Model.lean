import Covering.UnionCost
/-! The finite-template principle applied at the extremal density.
No choice of palette size after the host limit is required. -/
open Finset
noncomputable section
namespace Covers.Lower
open Classical Law
variable {W C X Y : Type} [Fintype C] [DecidableEq C] [Fintype X] [Nonempty X]
    [Fintype Y] [Nonempty Y]

theorem model (A : Finset (Finset W)) (F : Y → W → C) (e : X → Multiset C)
    {r t : ℕ} (i : W ↪ C) (proper : ∀ y, ∀ a ∈ A, (a.val.map (F y)).Nodup)
    (hr : ∀ a ∈ A, a.card = r) (ht : t ≤ A.card) :
    ∃ P : Multiset C → Prop, (∀ y, accepted A t (F y) P) ∧
      (flat X).avg (fun x => flag (P (e x))) ≤ density A r t := by
  by_contra! no
  let u := Fintype.card X * density A r t
  have hu : 0 ≤ u := mul_nonneg (Nat.cast_nonneg _) (density_nonneg ..)
  have all (P : Multiset C → Prop) (hp : ∀ y, accepted A t (F y) P) :
      ⌊u⌋₊+1 ≤ (univ.filter fun x => P (e x)).card := by
    rw [Nat.succ_le_iff,Nat.floor_lt hu]
    have h := no P hp
    rw [flat_flag,lt_div_iff₀ (by positivity),count_eq,mul_comm] at h
    exact h
  have b := template A F univ e r t _ i proper all hr ht
  rw [card_univ,Nat.cast_add,Nat.cast_one] at b
  exact (Nat.lt_floor_add_one u).not_ge b

lemma average_rule {Z : Type} [Fintype Z] [Nonempty Z] (Q : Z → Prop) (k : ℕ)
    (few : k * count (fun z => ¬Q z) < Fintype.card Z)
    (g : Z → ℝ) (nonneg : ∀ z, 0 ≤ g z) {c : ℝ} (hc : c ≤ 1) (h : ∀ z, Q z → c ≤ g z) :
    c ≤ (flat Z).avg g + 1/(k:ℝ) ∨ k = 0 := by
  by_cases hk : k = 0
  · exact Or.inr hk
  left
  have hi (z) : c ≤ g z + flag (¬Q z) := by
    by_cases hz : Q z
    · simpa [flag,hz] using h z hz
    simpa [flag,hz] using hc.trans (le_add_of_nonneg_left (nonneg z))
  have b := (flat Z).ge hi
  rw [Law.add,flat_flag] at b
  apply b.trans
  apply add_le_add le_rfl
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul,mul_comm]
  exact_mod_cast few.le

variable {V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
lemma almost_injective (k : ℕ)
    (large : k * (Fintype.card W * Fintype.card W) < Fintype.card V) :
    k * count (fun g : W → V => ¬Function.Injective g) < Fintype.card (W → V) := by
  by_contra! h
  obtain ⟨_,h₀,h₁⟩ := inject _ _ h large
  exact h₀ h₁

omit [Fintype X] [Nonempty X] in
lemma avg_filter (A : Finset X) [Nonempty ↥A] (P : X → Prop) :
    (flat ↥A).avg (fun x => flag (P x.val)) = ((A.filter P).card:ℝ) / A.card := by
  rw [avg]
  simp only [flat, Fintype.card_coe, ← mul_sum]
  rw [sum_coe_sort A (fun x => flag (P x)),card_filter,Nat.cast_sum]
  simp only [flag,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  ring

def combine (a : Multiset W) (b : Multiset V) : Multiset (W ⊕ V) :=
  a.map Sum.inl + b.map Sum.inr

omit [Fintype C] [DecidableEq C] [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V] in
lemma combine_map {E : Type} (a : Multiset W) (b : Multiset V) (g : W → C) (f : V → E) :
    (combine a b).map (Sum.map g f) = combine (a.map g) (b.map f) := by
  simp only [combine,Multiset.map_add,Multiset.map_map]
  rfl

omit [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V] in
lemma combine_nodup (a : Finset W) (b : Finset V) : (combine a.val b.val).Nodup := by
  rw [combine,Multiset.nodup_add]
  refine ⟨Multiset.Nodup.map Sum.inl_injective a.nodup,
    Multiset.Nodup.map Sum.inr_injective b.nodup,Multiset.disjoint_left.mpr ?_⟩
  intro i hi hi'
  obtain ⟨j,_,rfl⟩ := Multiset.mem_map.mp hi
  obtain ⟨k,_,h⟩ := Multiset.mem_map.mp hi'
  contradiction
end Covers.Lower

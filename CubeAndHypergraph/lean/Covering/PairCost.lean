import Covering.Colliding

/-! Normalized cost of the collision part. The ratio of layer sizes
cancels the number of ways of choosing a pair from the ambient positions. -/
noncomputable section
open Finset Classical
namespace Cube.Compress
variable {n d l t q s : ℕ} [NeZero q]

def fee (q n d l t : ℕ) := (number q d l:ℝ)*density q n d l t

omit [NeZero q] in
lemma pair_count (q d : ℕ) (hl : 2 ≤ l) :
    number q d l * l.choose 2 = d.choose 2 * number q (d-2) (l-2) := by
  unfold number
  rw [mul_right_comm,Nat.choose_mul hl,mul_assoc,show d-2-(l-2) = d-l by omega]

omit [NeZero q] in
lemma pair_le (q : ℕ) (hl : 2 ≤ l) (hd : l ≤ d) :
    number q (d-2) (l-2) ≤ number q d l := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.choose_pos hl)
  rw [pair_count q d hl,mul_comm]
  exact Nat.mul_le_mul_right _ (Nat.choose_le_choose 2 hd)

lemma backup (f : Fin n → Fin s) (hf : s*(collisions f).card ≤ n.choose 2)
    (hl : 2 ≤ l) (hn : l ≤ n) (ht : t ≤ number q (d-2) (l-2)) :
    ∃ T ⊆ layer (Fin n) q l,
      (∀ D : Finset (Fin n), D.card = d → ¬ Set.InjOn f ↑D →
        ∀ x : Word n q, t ≤ (T ∩ row D x l).card) ∧
      s*T.card ≤ n.choose 2 * least q (n-2) (d-2) (l-2) t := by
  obtain ⟨S,hS,eS⟩ := mem_image.mp (least_mem (n := n-2) ht)
  obtain ⟨hS,hm⟩ := mem_filter.mp hS
  have lift (A : Finset (Fin n)) : ∃ U, A ∈ collisions f →
      U ⊆ layer (Fin n) q l ∧ U.card ≤ S.card ∧
        ∀ D : Finset (Fin n), D.card = d → A ⊆ D → ∀ x : Word n q,
          t ≤ (U ∩ row D x l).card := by
    by_cases ha : A ∈ collisions f
    · obtain ⟨T,hT⟩ := fixed_copy (mem_powersetCard.mp (mem_filter.mp ha).1).2
        hl hn (mem_powerset.mp hS) hm
      exact ⟨T,fun _ => hT⟩
    exact ⟨∅,fun h => (ha h).elim⟩
  choose U hU using lift
  refine ⟨(collisions f).biUnion U,biUnion_subset.mpr fun A ha => (hU A ha).1,?_,?_⟩
  · intro D hd hi x
    obtain ⟨A,ha,hs⟩ := has_pair hi
    apply ((hU A ha).2.2 D hd hs x).trans
    exact card_le_card fun _ h => mem_inter.mpr
      ⟨mem_biUnion.mpr ⟨A,ha,(mem_inter.mp h).1⟩,(mem_inter.mp h).2⟩
  have he : ((collisions f).biUnion U).card ≤ (collisions f).card * S.card :=
    card_biUnion_le.trans ((sum_le_sum (g := fun _ => S.card)
      fun A ha => (hU A ha).2.1).trans (sum_const_nat (by intros; rfl)).le)
  rw [← eS]
  apply le_trans (Nat.mul_le_mul_left _ he)
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ hf

lemma backup_cost (hs : 0 < s) (hl : 2 ≤ l) (hn : l ≤ n) {a : ℕ}
    (ha : s*a ≤ n.choose 2 * least q (n-2) (d-2) (l-2) t) :
    (number q d l:ℝ)*a ≤ (d.choose 2:ℝ)/s * fee q (n-2) (d-2) (l-2) t * number q n l := by
  have sp : (0:ℝ) < s := Nat.cast_pos.mpr hs
  have np : (0:ℝ) < number q (n-2) (l-2) :=
    Nat.cast_pos.mpr (number_pos (by omega))
  unfold fee density
  field_simp
  have e : number q d l*a*s*number q (n-2) (l-2) ≤
      d.choose 2*number q (d-2) (l-2)*least q (n-2) (d-2) (l-2) t * number q n l := by
    calc
      _ = number q d l*(s*a)*number q (n-2) (l-2) := by ring
      _ ≤ number q d l*(n.choose 2 * least q (n-2) (d-2) (l-2) t)*number q (n-2) (l-2) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ha)
      _ = number q d l*(n.choose 2*number q (n-2) (l-2))*least q (n-2) (d-2) (l-2) t := by ring
      _ = _ := by rw [← pair_count q n hl,← pair_count q d hl]; ring
  exact_mod_cast e

end Cube.Compress

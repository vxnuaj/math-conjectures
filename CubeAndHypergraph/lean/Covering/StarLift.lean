import Covering.Vertex

/-! Fixing the set of stars turns a row into an ordinary vertex row on
the complementary coordinates. Choices for different star sets are disjoint. -/
open Finset Classical
noncomputable section
namespace Cube
variable {q d n l s : ℕ} [NeZero q] {p : ℝ}

def install (A : Finset (Fin n)) (e : Fin (n-l) ↪ Fin n)
    (y : Word (n-l) q) : Cell (Fin n) q := fun i =>
  if i ∈ A then none else some (Function.extend e y (fun _ => 0) i)

lemma install_stars (A : Finset (Fin n)) (e : Fin (n-l) ↪ Fin n)
    (y : Word (n-l) q) : stars (install A e y) = A := by
  ext i; by_cases hi : i ∈ A <;> simp [hi,install]

lemma install_at {A : Finset (Fin n)} {e : Fin (n-l) ↪ Fin n}
    (he : ∀ i, i ∈ Aᶜ ↔ ∃ j, e j = i) (y : Word (n-l) q) (j : Fin (n-l)) :
    install A e y (e j) = some (y j) := by
  have hn := mem_compl.mp ((he _).mpr ⟨j,rfl⟩)
  rw [install,if_neg hn,e.injective.extend_apply]

lemma star_copy {A : Finset (Fin n)} (ha : A.card = l)
    {S : Finset (Word (n-l) q)} (hs : vertexHits S (d-l) s) :
    ∃ T : Finset (Cell (Fin n) q), T.card ≤ S.card ∧ (∀ P ∈ T, stars P = A) ∧
      ∀ D : Finset (Fin n), D.card = d → A ⊆ D → ∀ x : Word n q,
        s ≤ (T ∩ row D x l).card := by
  obtain ⟨e,he⟩ := enumerate (show Aᶜ.card = n-l by rw [card_compl,ha,Fintype.card_fin])
  refine ⟨S.image (install A e),card_image_le,?_,?_⟩
  · intro P hp
    obtain ⟨y,_,rfl⟩ := mem_image.mp hp
    exact install_stars .. 
  intro D hd hAD x
  let E := (D \ A).preimage e e.injective.injOn
  have hc : E.card = d-l := by
    have hh : (D \ A).filter (fun i => i ∈ Set.range e) = D \ A :=
      filter_true_of_mem fun i hi => (he _).mp (mem_compl.mpr (mem_sdiff.mp hi).2)
    unfold E; rw [card_preimage,hh,card_sdiff_of_subset hAD,ha,hd]
  have hi : Function.Injective (install (q := q) A e) := by
    intro y z h
    funext j
    exact Option.some.inj (by rw [← install_at he y,← install_at he z,h])
  apply (hs E hc (x ∘ e)).trans
  rw [← card_image_of_injective _ hi]
  apply card_le_card
  intro P hp
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hp
  obtain ⟨hy,hf⟩ := mem_inter.mp hy
  refine mem_inter.mpr ⟨mem_image_of_mem _ hy,
    mem_row.mpr ⟨by rw [install_stars,ha],fun i hi => ?_⟩⟩
  obtain ⟨j,rfl⟩ := (he i).mp (mem_compl.mpr (mt (@hAD i) hi))
  rw [install_at he,onFace.mp hf j (by simp [E,hi])]
  rfl

theorem affordable.stars_lift (hc : affordable (Fin (n-l)) q (d-l) 0 s p) :
    affordable (Fin n) q d l (d.choose l*s) p := by
  obtain ⟨S,hs,hc⟩ := affordable_zero.mp hc
  have he : ∀ A : Finset (Fin n), ∃ T : Finset (Cell (Fin n) q),
      A.card = l → T.card ≤ S.card ∧ (∀ P ∈ T, stars P = A) ∧
      ∀ D : Finset (Fin n), D.card = d → A ⊆ D → ∀ x : Word n q,
        s ≤ (T ∩ row D x l).card := by
    intro A
    by_cases ha : A.card = l
    · obtain ⟨T,ht⟩ := star_copy (d := d) ha hs
      exact ⟨T,fun _ => ht⟩
    exact ⟨∅,fun h => (ha h).elim⟩
  choose T ht using he
  let U := (univ : Finset (Fin n)).powersetCard l
  refine ⟨U.biUnion T,?_,?_,?_⟩
  · intro P hp
    obtain ⟨A,ha,hp⟩ := mem_biUnion.mp hp
    have hh := (mem_powersetCard.mp ha).2
    rw [mem_layer,(ht A hh).2.1 P hp,hh]
  · intro D hd x
    let R := U.biUnion T ∩ row D x l
    have hm : Set.MapsTo stars (R : Set (Cell (Fin n) q)) ↑(D.powersetCard l) :=
      fun _ hp => mem_powersetCard.mpr
        ⟨stars_sub (mem_inter.mp hp).2,(mem_row.mp (mem_inter.mp hp).2).1⟩
    rw [card_eq_sum_card_fiberwise hm,← hd,← card_powersetCard]
    rw [← sum_const_nat (s := D.powersetCard l) (f := fun _ => s) (by intros; rfl)]
    refine sum_le_sum fun A ha => ?_
    obtain ⟨hh,he⟩ := mem_powersetCard.mp ha
    apply ((ht A he).2.2 D hd hh x).trans
    apply card_le_card
    intro P hp
    obtain ⟨htp,hp⟩ := mem_inter.mp hp
    exact mem_filter.mpr ⟨mem_inter.mpr ⟨mem_biUnion.mpr
      ⟨A,mem_powersetCard.mpr ⟨subset_univ _,he⟩,htp⟩,hp⟩,(ht A he).2.1 _ htp⟩
  apply le_trans (Nat.cast_le.mpr (card_biUnion_le.trans ((sum_le_sum
    (g := fun _ => S.card) fun A ha => (ht A (mem_powersetCard.mp ha).2).1).trans
      (sum_const_nat (by intros; rfl)).le)))
  rw [card_powersetCard,card_univ,Fintype.card_fin,layer_card,Fintype.card_fin,number,
    Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,mul_left_comm p]
  exact mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _)

end Cube

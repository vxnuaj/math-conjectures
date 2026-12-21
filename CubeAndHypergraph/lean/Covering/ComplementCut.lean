import Covering.PartiteProduct

/-! Complementary edges. If three omissions always cover more than
twice their rank, at most two complementary edges can be rainbow. -/
noncomputable section
open Finset Classical
namespace Covers.Partite

variable {W V E J : Type} [Fintype W] [DecidableEq W] [Fintype E]
    {r s : ℕ} {G : E → Finset W} {H : J → Finset V}

def wide (G : E → Finset W) (r : ℕ) := ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
    2*r < (G i ∪ G j ∪ G k).card

def opposite (G : E → Finset W) (e : E) := (G e)ᶜ

omit [Fintype E] in
lemma opposite_size (hg : ∀ i, (G i).card = r) (hn : Fintype.card W = r+s)
    (i : E) : (opposite G i).card = s := by
  rw [opposite,card_compl,hg,hn,Nat.add_sub_cancel_left]

omit [Fintype E] in
lemma opposite_inj (hi : Function.Injective G) : Function.Injective (opposite G) :=
  compl_injective.comp hi

omit [Fintype E] in
lemma common (f : W → Fin s) {a b : Finset W}
    (ha : (aᶜ.val.map f).Nodup) (hb : (bᶜ.val.map f).Nodup) (hc : bᶜ.card = s)
    {x : W} (hx : x ∉ a) (hy : x ∈ b) : f x ∈ a.image f := by
  have h : f x ∈ bᶜ.val.map f := by
    rw [full hb (by rw [Multiset.card_map,Fintype.card_fin];exact hc)]
    exact mem_univ (f x)
  obtain ⟨y,hy',e⟩ := Multiset.mem_map.mp h
  refine mem_image.mpr ⟨y,?_,e⟩
  by_contra h'
  have z := (Multiset.nodup_map_iff_inj_on aᶜ.nodup).mp ha
    y (show y ∈ aᶜ.val from mem_compl.mpr h') x (show x ∈ aᶜ.val from mem_compl.mpr hx) e
  exact (mem_compl.mp (show y ∈ bᶜ from hy')) (z.symm ▸ hy)

theorem opposite_le (hs : wide G r) (hg : ∀ i, (G i).card = r)
    (hn : Fintype.card W = r+s) : best (opposite G) s ≤ 2 := by
  apply best_le
  intro f
  by_contra! h
  obtain ⟨i,hi,j,hj,k,hk,hij,hik,hjk⟩ := two_lt_card.mp h
  have hc := opposite_size hg hn
  have hi' := (mem_filter.mp hi).2
  let U := G i ∪ G j ∪ G k
  have hl : (U \ G i).card ≤ ((G i).image f).card := by
    apply card_le_card_of_injOn f
    · intro x hx
      obtain ⟨h1,h2⟩ := mem_sdiff.mp hx
      rcases mem_union.mp h1 with h'|h'
      · rcases mem_union.mp h' with h3|h3
        · exact (h2 h3).elim
        exact common f hi' (mem_filter.mp hj).2 (hc j) h2 h3
      exact common f hi' (mem_filter.mp hk).2 (hc k) h2 h'
    intro x hx y hy
    apply (Multiset.nodup_map_iff_inj_on (opposite G i).nodup).mp hi'
    · exact mem_compl.mpr (mem_sdiff.mp hx).2
    exact mem_compl.mpr (mem_sdiff.mp hy).2
  have ht := hl.trans (card_image_le.trans_eq (hg i))
  have hU : G i ⊆ U := (subset_union_left.trans subset_union_left)
  have hu := card_sdiff_add_card_eq_card hU
  have hw : 2*r < U.card := hs i j k hij hik hjk
  rw [hg] at hu
  omega

omit [DecidableEq W] in
lemma diagonal (G : E → Finset W) [DecidableEq W] (hn : Fintype.card W = r+s) :
    Fintype.card E ≤ best (join G (opposite G)) (r+s) := by
  let e := Fintype.equivFinOfCardEq hn
  let f : W ⊕ W → Fin (r+s) := Sum.elim e e
  apply le_trans _ (bound (join G (opposite G)) f)
  rw [← card_univ]
  apply card_le_card_of_injOn (fun i => (i,i)) _ (fun _ _ _ _ h => congrArg Prod.fst h)
  intro i _
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  rw [join_map]
  change ((G i).val.map e + (G i)ᶜ.val.map e).Nodup
  rw [← Multiset.map_add]
  apply Multiset.Nodup.map e.injective
  exact Multiset.nodup_add.mpr ⟨(G i).nodup,(G i)ᶜ.nodup,disjoint_val.mpr disjoint_compl_right⟩

omit [Fintype W] [DecidableEq W] [Fintype E] in
lemma join_inj (hi : Function.Injective G) (hj : Function.Injective H) :
    Function.Injective (join G H) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ he
  have e := congrArg Finset.val he
  change Lower.combine (G a).val (H b).val = Lower.combine (G c).val (H d).val at e
  apply Prod.ext
  · apply hi
    ext x
    simpa [Lower.combine] using (show Sum.inl x ∈ Lower.combine (G a).val (H b).val ↔
      Sum.inl x ∈ Lower.combine (G c).val (H d).val by rw [e])
  apply hj
  ext x
  simpa [Lower.combine] using (show Sum.inr x ∈ Lower.combine (G a).val (H b).val ↔
    Sum.inr x ∈ Lower.combine (G c).val (H d).val by rw [e])

end Covers.Partite

import Covering.Partner
import Covering.Projection

/-! The maximum partite subgraph of a disjoint product. For a graph
times any uniform hypergraph, the two bounds coincide. -/
noncomputable section
open Finset Classical
namespace Covers.Partite
open Lower
variable {W V E J C : Type} [Fintype W] [Fintype V] [Fintype E] [Fintype J]
    {r s : ℕ} {G : E → Finset W} {H : J → Finset V}

def join (G : E → Finset W) (H : J → Finset V) (p : E × J) : Finset (W ⊕ V) :=
  markPair (G p.1,H p.2)

omit [Fintype W] [Fintype V] [Fintype E] [Fintype J] in
lemma sizes (hG : ∀ i, (G i).card = r) (hH : ∀ j, (H j).card = s)
    (p : E × J) : (join G H p).card = r+s := by
  change (combine (G p.1).val (H p.2).val).card = _
  rw [combine,Multiset.card_add,Multiset.card_map,Multiset.card_map]
  exact congrArg₂ (· + ·) (hG _) (hH _)

omit [Fintype W] [Fintype V] [Fintype E] [Fintype J] in
lemma join_map (f : W ⊕ V → C) (p : E × J) :
    (join G H p).val.map f =
      (G p.1).val.map (f ∘ Sum.inl) + (H p.2).val.map (f ∘ Sum.inr) := by
  change (combine (G p.1).val (H p.2).val).map f = _
  rw [combine,Multiset.map_add,Multiset.map_map,Multiset.map_map]

omit [Fintype W] [Fintype V] in
lemma count_join (hG : ∀ i, (G i).card = r) (hH : ∀ j, (H j).card = s)
    (f : W ⊕ V → Fin (r+s)) :
    units (join G H) f = ∑ i, (partners H (f ∘ Sum.inr) ((G i).val.map (f ∘ Sum.inl))).card := by
  rw [units,card_filter,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  rw [partners,card_filter]
  apply sum_congr rfl
  intro j _
  have he : ((join G H (i,j)).val.map f).Nodup ↔
      (G i).val.map (f ∘ Sum.inl) + (H j).val.map (f ∘ Sum.inr) = univ.val := by
    constructor
    · intro hn
      rw [← join_map (p:=(i,j))]
      exact full hn (by rw [Multiset.card_map,Fintype.card_fin]; exact sizes hG hH _)
    intro hm
    rw [join_map]
    exact hm.symm ▸ univ.nodup
  exact if_congr he rfl rfl

theorem product_upper (hr : 2 ≤ r) (hs : 0 < s)
    (hG : ∀ i, (G i).card = r) (hH : ∀ j, (H j).card = s) :
    2*chance r*(best (join G H) (r+s):ℝ) ≤ (best G r:ℝ)*best H s := by
  obtain ⟨f,hf⟩ := attain (join G H) (by omega : 0 < r+s)
  rw [← hf,count_join hG hH,Nat.cast_sum]
  apply weighted G (f ∘ Sum.inl) hr _ (fun _ => single hs hH) _ (fun _ _ h => two hs hH h)
  intro i hi
  obtain ⟨j,hj⟩ := card_pos.mp hi
  exact ⟨(nodup_partner hj).1,by rw [Multiset.card_map];exact hG _⟩

theorem product_lower (hr : 0 < r) (hs : 0 < s) (G : E → Finset W) (H : J → Finset V) :
    best G r * best H s ≤ best (join G H) (r+s) := by
  obtain ⟨f,hf⟩ := attain G hr
  obtain ⟨g,hg⟩ := attain H hs
  let F : W ⊕ V → Fin (r+s) := finSumFinEquiv ∘ Sum.map f g
  apply le_trans _ (bound (join G H) F)
  rw [← hf,← hg,units,units,← card_product]
  apply card_le_card
  rintro ⟨i,j⟩ h
  obtain ⟨hi,hj⟩ := mem_product.mp h
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  let a : Finset (Fin r) := ⟨_,(mem_filter.mp hi).2⟩
  let b : Finset (Fin s) := ⟨_,(mem_filter.mp hj).2⟩
  change ((combine (G i).val (H j).val).map (finSumFinEquiv ∘ Sum.map f g)).Nodup
  rw [← Multiset.map_map,combine_map]
  exact Multiset.Nodup.map finSumFinEquiv.injective (combine_nodup a b)

theorem graph_product (hs : 0 < s)
    (hG : ∀ i, (G i).card = 2) (hH : ∀ j, (H j).card = s) :
    best (join G H) (2+s) = best G 2 * best H s := by
  have hu := product_upper (by decide) hs hG hH
  norm_num [chance,Nat.factorial] at hu
  apply le_antisymm _ (product_lower (by decide) hs G H)
  exact_mod_cast hu

end Covers.Partite

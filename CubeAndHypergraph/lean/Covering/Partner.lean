import Covering.RainbowWeights

/-! Completion in the second factor. Two different first palettes
have disjoint families of completions in a common partite section. -/
noncomputable section
open Finset Classical
namespace Covers.Partite
variable {C V J : Type} [Fintype C] [DecidableEq C] [Fintype V] [Fintype J]
    {r s : ℕ} {H : J → Finset V} {g : V → C} {a b : Multiset C}

omit [DecidableEq C] in
lemma full {m : Multiset C} (hd : m.Nodup) (hc : m.card = Fintype.card C) :
    m = (univ : Finset C).val := congrArg Finset.val (eq_univ_of_card ⟨m,hd⟩ hc)

def partners (H : J → Finset V) (g : V → C) (a : Multiset C) :=
  univ.filter fun j => a + (H j).val.map g = univ.val

omit [Fintype V] in
lemma unique_partner {i j : J} (hi : i ∈ partners H g a) (hj : j ∈ partners H g a) :
    (H i).val.map g = (H j).val.map g :=
  add_left_cancel ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)

omit [Fintype V] in
lemma nodup_partner {i : J} (hi : i ∈ partners H g a) :
    a.Nodup ∧ ((H i).val.map g).Nodup := by
  have h : (a+(H i).val.map g).Nodup := (mem_filter.mp hi).2.symm ▸ univ.nodup
  exact ⟨(Multiset.nodup_add.mp h).1,(Multiset.nodup_add.mp h).2.1⟩

omit [Fintype V] in
lemma disjoint_partner (h : a ≠ b) : Disjoint (partners H g a) (partners H g b) := by
  refine disjoint_left.mpr fun _ hi hj => h ?_
  exact add_right_cancel ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)

variable [DecidableEq J]

omit [DecidableEq J] in
lemma single (hs : 0 < s) (hH : ∀ j, (H j).card = s) :
    (partners H g a).card ≤ best H s := by
  rcases eq_empty_or_nonempty (partners H g a) with he|⟨i,hi⟩
  · simp [he]
  have hd := (nodup_partner hi).2
  have hc : ((H i).val.map g).card = s := by rw [Multiset.card_map]; exact hH _
  obtain ⟨f,hf,_⟩ := together hd hd hc hc hs
  apply le_trans _ (bound H (f ∘ g))
  apply card_le_card
  intro j hj
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  rwa [← Multiset.map_map,unique_partner hj hi]

lemma two (hs : 0 < s) (hH : ∀ j, (H j).card = s) (h : a ≠ b) :
    (partners H g a).card + (partners H g b).card ≤ best H s := by
  rcases eq_empty_or_nonempty (partners H g a) with he|⟨i,hi⟩
  · rw [he,card_empty,zero_add]; exact single hs hH
  rcases eq_empty_or_nonempty (partners H g b) with he|⟨j,hj⟩
  · rw [he,card_empty,add_zero]; exact single hs hH
  have hc (k) : ((H k).val.map g).card = s := by rw [Multiset.card_map]; exact hH _
  obtain ⟨f,hf,hf'⟩ := together (nodup_partner hi).2 (nodup_partner hj).2 (hc i) (hc j) hs
  rw [← card_union_of_disjoint (disjoint_partner (H:=H) (g:=g) h)]
  apply le_trans _ (bound H (f ∘ g))
  apply card_le_card
  intro k hk
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  rw [← Multiset.map_map]
  rcases mem_union.mp hk with hk|hk
  · rwa [unique_partner hk hi]
  rwa [unique_partner hk hj]

end Covers.Partite

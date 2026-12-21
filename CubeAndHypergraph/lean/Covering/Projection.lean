import Covering.Link
import Covering.Sandwich
import Covering.Single

/-! Nonlinear projection for arbitrary subfamilies of the Cartesian
edge product on disjoint vertex sets. -/
open Finset
noncomputable section
namespace Covers.Lower
open Classical

variable {D W V J : Type} [Fintype D] [DecidableEq D] [Fintype W] [DecidableEq W]
    [Fintype V] [DecidableEq V] [Fintype J] [Nonempty J]
    (R : Finset (Finset D)) (G : J → Finset W) (B : Finset (Finset V))
    (φ : D ↪ W ⊕ V) {t u r s q : ℕ}

def splits :=
  ∀ w ∈ R, ∃ j : J, ∃ b ∈ B, w.val.map φ = combine (G j).val b.val

def fold (f : W → W) (hf : ∀ j, ((G j).val.map f).Nodup) (j : J) : Finset W :=
  ⟨_,hf j⟩

variable (decomp : splits R G B φ) (f : W → W) (hf : ∀ j, ((G j).val.map f).Nodup)

omit [Fintype D] [DecidableEq D] [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V] [Fintype J] [Nonempty J] in
lemma fold_eq (x : Finset D) (j : J) (b : Finset V)
    (e : x.val.map φ = combine (G j).val b.val) :
    x.val.map (Sum.map f id ∘ φ) = combine (fold G f hf j).val b.val := by
  rw [← Multiset.map_map,e,combine_map,Multiset.map_id]
  rfl

include decomp in
omit [Fintype D] [DecidableEq D] [Fintype W] [Fintype V] [Nonempty J] in
lemma folded_projects (h : (u-1) * Fintype.card J < t) :
    projects R (univ.image (fold G f hf)) B (Sum.map f id ∘ φ) t u := by
  intro P hp
  let A := univ.image (fold G f hf)
  let S := R.filter fun x => P (x.val.map (Sum.map f id ∘ φ))
  let U := B.filter fun b => ∃ a : ↥A, P (combine a.val.val b.val)
  let pair := fun x : J × Finset V => combine (G x.1).val x.2.val
  let label := fun x : Finset D => x.val.map φ
  have sub : S.image label ⊆ (univ ×ˢ U).image pair := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨hx,p⟩ := mem_filter.mp hx
    obtain ⟨j,b,hb,e⟩ := decomp x hx
    refine mem_image.mpr ⟨(j,b),mem_product.mpr ⟨mem_univ _,mem_filter.mpr
      ⟨hb,⟨fold G f hf j,mem_image_of_mem _ (mem_univ _)⟩,?_⟩⟩,e.symm⟩
    rwa [← fold_eq G φ f hf x j b e]
  have b := (card_le_card sub).trans card_image_le
  have i : Function.Injective label := fun _ _ he =>
    val_injective (Multiset.map_injective φ.injective he)
  rw [card_image_of_injective _ i,card_product,card_univ,mul_comm] at b
  exact Nat.le_of_pred_lt (Nat.lt_of_mul_lt_mul_right ((h.trans_le hp).trans_le b))

include decomp in
omit [DecidableEq D] in
theorem projection (hR : ∀ x ∈ R, x.card = q) (ht : t ≤ R.card)
    (hG : ∀ j, (G j).card = r) (hB : ∀ b ∈ B, b.card = s)
    (hu : u ≤ B.card) (h : (u-1)*Fintype.card J < t) :
    density B s u ≤ unionCost (homNumber G) (density R q t) := by
  obtain ⟨g,hg,c⟩ := realizedOnVertices G
  let A := univ.image (fold G g hg)
  have sz : A.card = homNumber G := by
    have e : A.image Finset.val = univ.image (fun j => (G j).val.map g) := by
      rw [show A = univ.image _ from rfl,image_image]
      rfl
    rw [← card_image_of_injective _ val_injective,e]
    exact le_antisymm c (hom_bound G W g hg)
  rw [← sz]
  have rankA : ∀ a ∈ A, a.card = r := by
    intro a ha
    obtain ⟨j,_,rfl⟩ := mem_image.mp ha
    change ((G j).val.map g).card = _
    rw [Multiset.card_map]
    exact hG j
  apply nonlinear R A B (Sum.map g id ∘ φ) _ (folded_projects R G B φ decomp g hg h) hR ht hB
    (fun a ha b hb => (rankA a ha).trans (rankA b hb).symm) (univ_nonempty.image _) hu
  intro x hx
  obtain ⟨j,b,_,e⟩ := decomp x hx
  rw [fold_eq G φ g hg x j b e]
  exact combine_nodup _ _

def markPair (x : Finset W × Finset V) : Finset (W ⊕ V) :=
  ⟨_,combine_nodup x.1 x.2⟩

def product := ((univ.image G) ×ˢ B).image markPair

lemma ordinary (inj : Function.Injective G) (hG : ∀ j, (G j).card = r)
    (hB : ∀ b ∈ B, b.card = s) (ht : t ≤ Fintype.card J * B.card)
    (hu : u ≤ B.card) (h : (u-1)*Fintype.card J < t) :
    density B s u ≤ unionCost (homNumber G) (density (product G B) (r+s) t) := by
  have m : Function.Injective (markPair (W := W) (V := V)) := by
    rintro ⟨a,b⟩ ⟨c,d⟩ he
    have e := congrArg Finset.val he
    change combine a.val b.val = combine c.val d.val at e
    apply Prod.ext
    · ext x
      simpa [combine] using (show Sum.inl x ∈ combine a.val b.val ↔
        Sum.inl x ∈ combine c.val d.val by rw [e])
    · ext x
      simpa [combine] using (show Sum.inr x ∈ combine a.val b.val ↔
        Sum.inr x ∈ combine c.val d.val by rw [e])
  apply projection (product G B) G B (Function.Embedding.refl _) _ _ _ hG hB hu h
  · intro x hx
    obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp hx
    obtain ⟨ha,hb⟩ := mem_product.mp hab
    obtain ⟨j,_,rfl⟩ := mem_image.mp ha
    exact ⟨j,b,hb,Multiset.map_id _⟩
  · intro x hx
    obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp hx
    obtain ⟨ha,hb⟩ := mem_product.mp hab
    obtain ⟨j,_,rfl⟩ := mem_image.mp ha
    change (combine (G j).val b.val).card = _
    rw [combine,Multiset.card_add, Multiset.card_map,Multiset.card_map]
    exact congrArg₂ (· + ·) (hG j) (hB b hb)
  · rwa [product,card_image_of_injective _ m,card_product,card_image_of_injective _ inj,card_univ]

end Covers.Lower

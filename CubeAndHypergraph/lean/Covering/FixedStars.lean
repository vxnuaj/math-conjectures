import Covering.StarLift

/-! A cover of the residual cube gives a cover of the rows containing
a prescribed set of star positions. -/
open Finset Classical
noncomputable section
namespace Cube.Compress
variable {k n q d l t : ℕ}

def adjoin (e : Fin (n-k) ↪ Fin n) (P : Cell (Fin (n-k)) q) : Cell (Fin n) q :=
  Function.extend e P (fun _ => none)

lemma adjoin_at (e : Fin (n-k) ↪ Fin n) (P : Cell (Fin (n-k)) q) (j) :
    adjoin e P (e j) = P j := by rw [adjoin,e.injective.extend_apply]

lemma fixed_card (e : Fin (n-k) ↪ Fin n) (P : Cell (Fin (n-k)) q) :
    n-(stars (adjoin e P)).card = (n-k)-(stars P).card := by
  have h : (stars (adjoin e P))ᶜ = (stars P)ᶜ.image e := by
    ext i
    by_cases hi : ∃ j, e j = i
    · obtain ⟨j,rfl⟩ := hi
      simp [adjoin_at,mem_image,e.injective.eq_iff]
    simp [mem_image,adjoin,Function.extend,show ∀ j, e j ≠ i from not_exists.mp hi]
  have hc := congrArg Finset.card h
  rw [card_image_of_injective _ e.injective,card_compl,card_compl,Fintype.card_fin,
    Fintype.card_fin] at hc
  exact hc

 

lemma fixed_layer (e : Fin (n-k) ↪ Fin n) (P : Cell (Fin (n-k)) q)
    (hkl : k ≤ l) (hln : l ≤ n) (hp : P ∈ layer (Fin (n-k)) q (l-k)) :
    adjoin e P ∈ layer (Fin n) q l := by
  have hc := fixed_card e P
  rw [(mem_filter.mp hp).2] at hc
  have hs := card_le_univ (stars (adjoin e P))
  rw [Fintype.card_fin] at hs
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  omega

lemma fixed_copy [NeZero q] {A : Finset (Fin n)} (hA : A.card = k) (hkl : k ≤ l) (hln : l ≤ n)
    {S : Finset (Cell (Fin (n-k)) q)} (hs : S ⊆ layer (Fin (n-k)) q (l-k))
    (hm : meet S (d-k) (l-k) t) :
    ∃ T ⊆ layer (Fin n) q l, T.card ≤ S.card ∧
      ∀ D : Finset (Fin n), D.card = d → A ⊆ D → ∀ x : Word n q,
        t ≤ (T ∩ row D x l).card := by
  obtain ⟨e,he⟩ := enumerate (show Aᶜ.card = n-k by rw [card_compl,hA,Fintype.card_fin])
  refine ⟨S.image (adjoin e),image_subset_iff.mpr (fun P hp => fixed_layer e P hkl hln (hs hp)),
    card_image_le,?_⟩
  intro D hd hAD x
  let E := (D \ A).preimage e e.injective.injOn
  have hc : E.card = d-k := by
    have hh : (D \ A).filter (fun i => i ∈ Set.range e) = D \ A :=
      filter_true_of_mem fun i hi => (he _).mp (mem_compl.mpr (mem_sdiff.mp hi).2)
    unfold E; rw [card_preimage,hh,card_sdiff_of_subset hAD,hA,hd]
  have hi : Function.Injective (adjoin (q := q) e) := by
    intro P Q h
    funext j
    rw [← adjoin_at e P,← adjoin_at e Q,h]
  apply (hm E hc (x ∘ e)).trans
  rw [← card_image_of_injective _ hi]
  apply card_le_card
  intro P hp
  obtain ⟨Q,hq,rfl⟩ := mem_image.mp hp
  obtain ⟨hq,hf⟩ := mem_inter.mp hq
  refine mem_inter.mpr ⟨mem_image_of_mem _ hq,mem_row.mpr
    ⟨mem_layer.mp (fixed_layer e Q hkl hln (hs hq)),fun i hi => ?_⟩⟩
  obtain ⟨j,rfl⟩ := (he i).mp (mem_compl.mpr (mt (@hAD i) hi))
  rw [adjoin_at,(mem_row.mp hf).2 j (by simp [E,hi])]
  rfl

end Cube.Compress

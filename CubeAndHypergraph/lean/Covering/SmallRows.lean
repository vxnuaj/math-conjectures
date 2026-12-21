import Covering.WeightedCover
import Covering.ColorSum

/-! A row containing a given compressed cell is determined by the m
additional free coordinates. This degree is independent of the alphabet. -/
open Finset Classical Covers.Alter
noncomputable section
namespace Cube.Compress

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {q d l t : ℕ} [NeZero q] {z : ℝ}

def rows (J : Type) [Fintype J] [DecidableEq J] (q d l : ℕ) :=
  (univ : Finset (Finset (Cell J q))).filter
    fun R => ∃ (D : Finset J) (x : J → Fin q), D.card = d ∧ row D x l = R

lemma rows_card (R) (hr : R ∈ rows J q d l) : R.card = number q d l := by
  obtain ⟨D,x,hD,rfl⟩ := (mem_filter.mp hr).2
  rw [row_card,hD]

lemma rows_degree (d l : ℕ) (P : Cell J q) :
    degree (rows J q d l) P ≤ (Fintype.card J).choose (d-l) := by
  rw [← card_univ,← card_powersetCard]
  apply card_le_card_of_surjOn (fun A => row (A ∪ stars P) (read P) l)
  intro R hR
  obtain ⟨hR,hP⟩ := mem_filter.mp hR
  obtain ⟨D,x,hD,rfl⟩ := (mem_filter.mp hR).2
  have hs := stars_sub hP
  refine ⟨D \ stars P,mem_powersetCard.mpr
    ⟨subset_univ _,by rw [card_sdiff_of_subset hs,hD,(mem_row.mp hP).1]⟩,?_⟩
  have hu : D \ stars P ∪ stars P = D := sdiff_union_of_subset hs
  have he (i) (hi : i ∉ D) : read P i = x i := by simp [read,(mem_row.mp hP).2 i hi]
  dsimp only
  rw [hu]
  ext Q
  rw [mem_row,mem_row]
  exact and_congr_right fun _ => forall_congr' fun i => forall_congr' fun hi => by rw [he i hi]

theorem distinct (f : I → J) (ht : 0 < t) (hu : t ≤ number q d l) (hz : 0 < z) :
    ∃ S ⊆ layer I q l,
      (∀ D : Finset I, D.card = d → Set.InjOn f ↑D →
        ∀ x : I → Fin q, t ≤ (S ∩ row D x l).card) ∧
      (number q d l:ℝ)*S.card ≤
        price t ((Fintype.card J).choose (d-l)) z * (layer I q l).card := by
  obtain ⟨S,hs,hc⟩ := pullback (layer I q l) (project f) (rows J q d l)
    (fun _ h => rows_card _ h) (rows_degree d l) ht hu hz
  refine ⟨_,filter_subset _ _,?_,hc⟩
  intro D hd hi x
  have h : (row D x l).image (project f) ∈ rows J q d l :=
    mem_filter.mpr ⟨mem_univ _,D.image f,vector f x,by rw [card_image_of_injOn hi,hd],
      (project_image hi x l).symm⟩
  apply (hs _ h).trans
  apply card_le_card_of_surjOn (project f)
  intro Q hQ
  obtain ⟨hq,hQ⟩ := mem_inter.mp hQ
  obtain ⟨P,hP,rfl⟩ := mem_image.mp hQ
  exact ⟨P,mem_inter.mpr ⟨mem_filter.mpr ⟨row_layer _ _ _ hP,hq⟩,hP⟩,rfl⟩

end Cube.Compress

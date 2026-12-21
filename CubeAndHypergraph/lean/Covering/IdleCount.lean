import Covering.IdleShift
import Mathlib.Data.Fintype.CardEmbedding

/-! A single count for ordinary words and injective words, with
an optional constraint on each free letter. -/
open Finset Classical
noncomputable section
namespace Cube.Idle

variable {I : Type} [Fintype I] [DecidableEq I] {q d l s : ℕ} [NeZero q]
    {g : Bool} {D A : Finset I} {x : I → Fin q} {B : Finset (Cell I q)}

def choices (g : Bool) (s m : ℕ) := if g then s.descFactorial m else s^m

lemma letter_count (g : Bool) (s : ℕ) (J : Type) [Fintype J] :
    choices g s (Fintype.card J) ≤
      (univ.filter fun y : J → Fin s => g = true → Function.Injective y).card := by
  cases g
  · simp [choices]
  have he : choices true s (Fintype.card J) = (univ : Finset (J ↪ Fin s)).card := by
    rw [card_univ,Fintype.card_embedding_eq,Fintype.card_fin]; rfl
  rw [he]
  exact card_le_card_of_injOn (fun y : J ↪ Fin s => y.toFun)
    (fun y _ => mem_filter.mpr ⟨mem_univ _,fun _ => y.injective⟩)
    (fun _ _ _ _ he => Function.Embedding.ext (congrFun he))

lemma fill_count (f : Fin s ↪ Fin q) (ha : A ∈ D.powersetCard l)
    (h : ∀ P ∈ hits g D x l, (∀ i ∈ D \ stars P, read P i ∈ Set.range f) → P ∈ B) :
    choices g s (D.card-l) ≤ (B.filter fun P => stars P = A).card := by
  obtain ⟨hs,rfl⟩ := mem_powersetCard.mp ha
  have hc := letter_count g s ↥(D \ A)
  rw [Fintype.card_coe,card_sdiff_of_subset hs] at hc
  apply hc.trans
  apply card_le_card_of_injOn (fun y => fill D A x (f ∘ y))
  · intro y hy
    let P := fill D A x (f ∘ y)
    have he : stars P = A := fill_stars ..
    have hr (i : I) (hi : i ∈ D \ A) : read P i = f (y ⟨i,hi⟩) :=
      read_fill x (f ∘ y) ⟨i,hi⟩
    have hg : Good g D P := by
      unfold Good
      rw [he]
      intro hg i hi j hj he'
      rw [hr i hi,hr j hj] at he'
      exact congrArg Subtype.val ((mem_filter.mp hy).2 hg (f.injective he'))
    refine mem_filter.mpr ⟨h P (mem_filter.mpr ⟨fill_mem hs x _,hg⟩) ?_,he⟩
    rw [he]
    exact fun i hi => ⟨y ⟨i,hi⟩,(hr _ hi).symm⟩
  intro y _ z _ he
  dsimp only at he
  funext i
  apply f.injective
  change (f ∘ y) i = (f ∘ z) i
  rw [← read_fill x (f ∘ y) i,he,read_fill]

lemma count (f : Fin s ↪ Fin q)
    (h : ∀ P ∈ hits g D x l, (∀ i ∈ D \ stars P, read P i ∈ Set.range f) → P ∈ B) :
    D.card.choose l * choices g s (D.card-l) ≤ B.card := by
  have hsum : (∑ A ∈ D.powersetCard l, choices g s (D.card-l)) =
      D.card.choose l * choices g s (D.card-l) := by
    rw [sum_const,smul_eq_mul,card_powersetCard]
  rw [← hsum]
  apply (sum_le_sum (fun A ha => fill_count f ha h)).trans
  let U := B.filter fun P => stars P ∈ D.powersetCard l
  have hc : Set.MapsTo stars (↑U : Set (Cell I q)) ↑(D.powersetCard l) :=
    fun _ hp => (mem_filter.mp hp).2
  apply le_trans _ (card_le_card (show U ⊆ B from filter_subset ..))
  rw [card_eq_sum_card_fiberwise hc]
  apply sum_le_sum
  intro A ha
  apply card_le_card
  intro P hp
  obtain ⟨hP,he⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨hP,by rwa [he]⟩,he⟩

end Cube.Idle

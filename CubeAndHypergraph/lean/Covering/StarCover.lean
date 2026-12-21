import Covering.Crossing

/-! Turning a near-facet covering on star sets into a cover of cells. -/
open Finset Real Classical
noncomputable section
namespace Cube
variable {q d l t n : ℕ} [NeZero q]

def onStars (R : Finset (Fin n) → Prop) (P : Cell (Fin n) q) := R (stars P)

lemma stars_filter (D : Finset (Fin n)) (x : Word n q) (l : ℕ) (R : Finset (Fin n) → Prop) :
    ((row D x l).filter (onStars R)).card =
      ((D.powersetCard l).filter R).card * q^(D.card-l) := by
  have hh : Set.MapsTo (stars (I := Fin n) (q := q))
      ↑((row D x l).filter (onStars R)) ↑((D.powersetCard l).filter R) := by
    intro P hp
    obtain ⟨hp,hR⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨stars_sub hp,(mem_row.mp hp).1⟩,hR⟩
  rw [card_eq_sum_card_fiberwise hh]
  apply sum_const_nat
  intro A ha
  obtain ⟨ha,hR⟩ := mem_filter.mp ha
  rw [← row_star_card D x l A ha]
  congr 1
  ext P
  simp only [mem_filter,onStars]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.symm ▸ hR⟩,h.2⟩⟩

lemma frac_split (hl : l ≤ d) : frac q d l t * d.choose l * (q:ℝ)^(d-l) = t := by
  have he := frac_mul (q := q) (t := t) hl
  rw [number,Nat.cast_mul,Nat.cast_pow,← mul_assoc] at he
  exact he

lemma frac_split' (hl : l ≤ d) : frac q d l t * (q:ℝ)^(d-l) * d.choose l = t := by
  rw [mul_right_comm,frac_split hl]

lemma frac_le (hl : l ≤ d) (ht : t ≤ number q d l) : frac q d l t ≤ 1 :=
  (div_le_one (Nat.cast_pos.mpr (number_pos hl))).mpr (Nat.cast_le.mpr ht)

theorem on_stars_cover {c : ℝ} (hl : l ≤ d) (R : Finset (Fin n) → Prop)
    (hh : ∀ D : Finset (Fin n), D.card = d →
      frac q d l t*d.choose l ≤ (((D.powersetCard l).filter R).card:ℝ))
    (hc : ((((univ : Finset (Fin n)).powersetCard l).filter R).card:ℝ) ≤ c*n.choose l) :
    affordable (Fin n) q d l t c := by
  refine ⟨(layer (Fin n) q l).filter (onStars R),filter_subset ..,?_,?_⟩
  · intro D hd x
    have he : (layer (Fin n) q l).filter (onStars R) ∩ row D x l =
        (row D x l).filter (onStars R) := by
      ext P
      simp only [mem_inter,mem_filter]
      exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨row_layer _ _ _ h.1,h.2⟩,h.1⟩⟩
    rw [he,stars_filter,hd]
    have hf := mul_le_mul_of_nonneg_right (hh D hd) (show 0 ≤ (q:ℝ)^(d-l) by positivity)
    rw [frac_split hl] at hf
    exact_mod_cast hf
  have he : row univ (0 : Word n q) l = layer (Fin n) q l := by ext; simp
  rw [layer_card,Fintype.card_fin,← he,stars_filter,card_univ,Fintype.card_fin,
    number,Nat.cast_mul,Nat.cast_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _)

end Cube

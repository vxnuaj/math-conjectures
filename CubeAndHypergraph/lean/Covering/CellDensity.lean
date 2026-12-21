import Covering.Cells

/-! The cell description agrees with the normalized-word counting
convention, allowing the stars to move. -/
open Finset
noncomputable section
namespace Cube

variable {q n : ℕ} [NeZero q]

def byStars (S : Finset (Cell (Fin n) q)) (A : Finset (Fin n)) :=
  (S.filter (fun P => stars P = A)).image read

theorem valid_byStars (S : Finset (Cell (Fin n) q)) : Valid 0 (byStars S) := by
  intro A x hx
  obtain ⟨P,hP,rfl⟩ := mem_image.mp hx
  obtain ⟨_,rfl⟩ := mem_filter.mp hP
  apply onFace.mpr
  intro i hi
  simp only [mem_compl,not_not] at hi
  simp [read,star.mp hi]

lemma read_inj (S : Finset (Cell (Fin n) q)) (A : Finset (Fin n)) :
    Set.InjOn (read (I := Fin n) (q := q)) ↑(S.filter (fun P => stars P = A)) := by
  intro P h Q h' e
  exact cell_ext ((mem_filter.mp h).2.trans (mem_filter.mp h').2.symm) e

lemma row_read (S : Finset (Cell (Fin n) q)) (D) (x : Word n q) (l)
    (A) (ha : A ∈ D.powersetCard l) :
    (byStars S A ∩ face D x) = byStars (S ∩ row D x l) A := by
  obtain ⟨hs,rfl⟩ := mem_powersetCard.mp ha
  ext y
  constructor
  · intro h
    obtain ⟨hy,hf⟩ := mem_inter.mp h
    obtain ⟨P,hP,rfl⟩ := mem_image.mp hy
    obtain ⟨hp,rfl⟩ := mem_filter.mp hP
    refine mem_image.mpr ⟨P,mem_filter.mpr ⟨mem_inter.mpr ⟨hp,mem_row.mpr ⟨rfl,?_⟩⟩,rfl⟩,rfl⟩
    intro i hi
    rw [← onFace.mp hf i hi,some_read (mt (@hs i) hi)]
  intro h
  obtain ⟨P,hP,rfl⟩ := mem_image.mp h
  obtain ⟨hP,rfl⟩ := mem_filter.mp hP
  obtain ⟨hp,hf⟩ := mem_inter.mp hP
  refine mem_inter.mpr ⟨mem_image.mpr ⟨P,mem_filter.mpr ⟨hp,rfl⟩,rfl⟩,onFace.mpr fun i hi => ?_⟩
  simp [read,(mem_row.mp hf).2 i hi]

theorem byStars_total (S : Finset (Cell (Fin n) q)) (l)
    (hl : S ⊆ layer (Fin n) q l) : total (byStars S) l = S.card := by
  have h : Set.MapsTo stars (S : Set (Cell (Fin n) q)) ↑((univ : Finset (Fin n)).powersetCard l) :=
    fun _ hp => mem_powersetCard.mpr ⟨subset_univ _,mem_layer.mp (hl hp)⟩
  rw [total,card_eq_sum_card_fiberwise h]
  exact sum_congr rfl fun A _ => card_image_of_injOn (read_inj S A)

theorem byStars_hits (S : Finset (Cell (Fin n) q)) (d l t) :
    Hits (byStars S) d l t ↔ meet S d l t := by
  unfold Hits meet
  refine forall_congr' fun D => forall_congr' fun _ => forall_congr' fun x => ?_
  have h : Set.MapsTo stars (↑(S ∩ row D x l) : Set (Cell (Fin n) q)) (D.powersetCard l) :=
    fun _ hp => mem_powersetCard.mpr ⟨stars_sub (mem_inter.mp hp).2,
      (mem_row.mp (mem_inter.mp hp).2).1⟩
  rw [card_eq_sum_card_fiberwise h]
  apply iff_of_eq; congr 1
  exact sum_congr rfl fun A ha => by
    rw [row_read _ _ _ _ _ ha]
    exact card_image_of_injOn (read_inj _ _)

variable {I : Type} [Fintype I] [DecidableEq I]

def affordable (I : Type) [Fintype I] [DecidableEq I] (q d l t : ℕ) (p : ℝ) :=
  ∃ S : Finset (Cell I q), S ⊆ layer I q l ∧ meet S d l t ∧
    (S.card:ℝ) ≤ p * (layer I q l).card

theorem full (I : Type) [Fintype I] [DecidableEq I] {d l t : ℕ}
    (ht : t ≤ number q d l) : affordable I q d l t 1 := by
  refine ⟨layer I q l,Subset.rfl,?_,by simp⟩
  intro D hd x
  rwa [inter_eq_right.mpr (row_layer ..),row_card,hd]

omit [NeZero q] in
theorem affordable.mono {d l t t' : ℕ} {p p' : ℝ}
    (h : affordable I q d l t p) (ht : t' ≤ t) (hp : p ≤ p') :
    affordable I q d l t' p' := by
  obtain ⟨S,hs,hh,hc⟩ := h
  exact ⟨S,hs,fun D hd x => ht.trans (hh D hd x),hc.trans
    (mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg _))⟩

variable {d l t : ℕ}

theorem affordable.export_bound {p : ℝ} (h : affordable (Fin n) q d l t p) :
    ∃ S : Finset (Fin n) → Finset (Word n q), Valid 0 S ∧ Hits S d l t ∧
      (total S l : ℝ) ≤ p * number q n l := by
  obtain ⟨S,hs,hh,hc⟩ := h
  refine ⟨byStars S,valid_byStars _,(byStars_hits ..).mpr hh,?_⟩
  rw [byStars_total S _ hs]
  rwa [layer_card,Fintype.card_fin] at hc

open Classical
def costs (q n d l t : ℕ) :=
  ((layer (Fin n) q l).powerset.filter (fun S => meet S d l t)).image Finset.card

theorem costs_ne (ht : t ≤ number q d l) : (costs q n d l t).Nonempty := by
  obtain ⟨S,hs,hh,_⟩ := full (Fin n) ht
  exact ⟨_,mem_image.mpr ⟨S,mem_filter.mpr ⟨mem_powerset.mpr hs,hh⟩,rfl⟩⟩

def least (q n d l t : ℕ) :=
  if h : (costs q n d l t).Nonempty then (costs q n d l t).min' h else number q n l

def density (q n d l t : ℕ) : ℝ := least q n d l t / (number q n l : ℝ)

theorem least_mem (ht : t ≤ number q d l) : least q n d l t ∈ costs q n d l t := by
  rw [least,dif_pos (costs_ne ht)]
  exact min'_mem _ _

theorem density_bound {p : ℝ} (hd : d ≤ n) (hl : l ≤ d) (ht : t ≤ number q d l) :
    density q n d l t ≤ p ↔ affordable (Fin n) q d l t p := by
  have hp : (0:ℝ) < number q n l := by exact_mod_cast number_pos (hl.trans hd)
  rw [density,div_le_iff₀ hp]
  constructor
  · intro h
    obtain ⟨S,hs,he⟩ := mem_image.mp (least_mem (n := n) ht)
    obtain ⟨hl',hh⟩ := mem_filter.mp hs
    refine ⟨S,mem_powerset.mp hl',hh,?_⟩
    rwa [layer_card,Fintype.card_fin,he]
  rintro ⟨S,hs,hh,hc⟩
  rw [layer_card,Fintype.card_fin] at hc
  apply le_trans _ hc
  rw [least,dif_pos (costs_ne ht)]
  exact Nat.cast_le.mpr (min'_le _ _ (mem_image.mpr
    ⟨S,mem_filter.mpr ⟨mem_powerset.mpr hs,hh⟩,rfl⟩))

theorem density_ge (hd : d ≤ n) (hl : l ≤ d) (ht : t ≤ number q d l) :
    (t:ℝ) / number q d l ≤ density q n d l t := by
  have hp : (0:ℝ) < number q d l := by exact_mod_cast number_pos hl
  have hp' : (0:ℝ) < number q n l := by exact_mod_cast number_pos (hl.trans hd)
  obtain ⟨S,hs,he⟩ := mem_image.mp (least_mem (n := n) ht)
  obtain ⟨hs,hh⟩ := mem_filter.mp hs
  have h := counting 0 _ hd hl (valid_byStars S) ((byStars_hits ..).mpr hh)
  rw [byStars_total S _ (mem_powerset.mp hs),he] at h
  rw [density,div_le_div_iff₀ hp hp']
  exact_mod_cast h

end Cube

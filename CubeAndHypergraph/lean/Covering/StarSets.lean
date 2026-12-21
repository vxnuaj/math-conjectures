import Covering.Palette

/-! Star sets with repeated colors are paid deterministically. This suffices
on a row with a repeated pair when the codimension is small. -/
open Finset Real Classical
noncomputable section
namespace Cube.Palette

variable {I C : Type} [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]
    {f : I → C} {D : Finset I} {l d M : ℕ} {p e : ℝ}

omit [Fintype I] [Fintype C] [DecidableEq C] in
lemma repeat_card (hd : D.card = d) (h : repeatAt f D) (l : ℕ) :
    d*((D.powersetCard l).filter fun A => ¬repeatAt f A).card ≤ 2*(d-l)*d.choose l := by
  unfold repeatAt Set.InjOn at h
  push Not at h
  obtain ⟨i,hi,j,hj,he,hn⟩ := h
  have hs : (D.powersetCard l).filter (fun A => ¬repeatAt f A) ⊆
      (D.erase i).powersetCard l ∪ (D.erase j).powersetCard l := by
    intro A ha
    obtain ⟨ha,hf⟩ := mem_filter.mp ha
    obtain ⟨ha,hc⟩ := mem_powersetCard.mp ha
    have hu : Set.InjOn f ↑A := Classical.byContradiction fun hu => hf hu
    have hr (k) (hk : k ∉ A) : A ∈ (D.erase k).powersetCard l :=
      mem_powersetCard.mpr ⟨fun a hb => mem_erase.mpr ⟨fun e => hk (e ▸ hb),ha hb⟩,hc⟩
    by_cases hm : i ∈ A
    · exact mem_union_right _ (hr j (fun hj' => hn (hu hm hj' he)))
    exact mem_union_left _ (hr i hm)
  apply le_trans (Nat.mul_le_mul_left _ ((card_le_card hs).trans (card_union_le ..)))
  rw [card_powersetCard,card_powersetCard,card_erase_of_mem hi,card_erase_of_mem hj,hd]
  have hh : (d-1).choose l*d = d.choose l*(d-l) := by
    have hpos : 0 < d := hd ▸ card_pos.mpr ⟨i,hi⟩
    have ht := Nat.choose_mul_succ_eq (d-1) l
    rwa [Nat.sub_add_cancel hpos] at ht
  nlinarith

omit [Fintype I] [Fintype C] [DecidableEq C] in
lemma repeated (hd : D.card = d) (hd' : 0 < d) (h : repeatAt f D)
    (hp : p ≤ 1-e) (hm : 2*((d-l:ℕ):ℝ) ≤ e*d) :
    p*d.choose l ≤ (((D.powersetCard l).filter (repeatAt f)).card:ℝ) := by
  let H := (D.powersetCard l).filter fun A => ¬repeatAt f A
  have hc : (((D.powersetCard l).filter (repeatAt f)).card:ℝ)+H.card = d.choose l := by
    rw [← Nat.cast_add,card_filter_add_card_filter_not,card_powersetCard,hd]
  have hh : (d:ℝ)*H.card ≤ 2*((d-l:ℕ):ℝ)*d.choose l := by exact_mod_cast repeat_card hd h l
  have he : (H.card:ℝ) ≤ e*d.choose l := by
    apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hd' : (0:ℝ)<d)
    apply (hh.trans (mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg _))).trans
    exact le_of_eq (by ring)
  linarith [mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg (d.choose l) : (0:ℝ) ≤ _)]

omit [Fintype I] [DecidableEq I] [Fintype C] in
lemma unique_color (hf : Set.InjOn f ↑D) (s : Finset C → Bool) (l : ℕ) :
    (((D.image f).powersetCard l).filter fun B => s B).card ≤
      ((D.powersetCard l).filter fun A => s (A.image f)).card := by
  apply card_le_card_of_surjOn (image f)
  intro B hB
  obtain ⟨hB,hs⟩ := mem_filter.mp hB
  obtain ⟨hb,hc⟩ := mem_powersetCard.mp hB
  let A := D.filter fun i => f i ∈ B
  have ha : A ⊆ D := filter_subset _ _
  have he : A.image f = B := by
    ext y
    constructor
    · intro hy
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
      exact (mem_filter.mp hi).2
    intro hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp (hb hy)
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,hy⟩,rfl⟩
  have ea := card_image_of_injOn (hf.mono (show (A : Set I) ⊆ D from ha))
  exact ⟨A,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨ha,by rw [← ea,he,hc]⟩,by rwa [he]⟩,he⟩

def chosen (f : I → C) (s : Finset C → Bool) (A : Finset I) :=
  repeatAt f A ∨ s (A.image f) = true

theorem star_sets (C : Type) [Fintype C] [DecidableEq C] (I : Type) [Fintype I] [DecidableEq I]
    (hd : 0 < d) (hl : l ≤ d)
    (hp : 0 ≤ p) (hp' : p ≤ 1-e) (he : 0 ≤ e) (he' : e ≤ 1/4)
    (hm : 2*((d-l:ℕ):ℝ) ≤ e*d)
    (hM : 0 < M) (hb : 2 ≤ (M:ℝ)*(e*p)) (hc : M*d^2 ≤ Fintype.card C)
    (hf : (Fintype.card C:ℝ)^d * exp (-(e^2*(p*d.choose l)/8)) ≤ e) :
    ∃ R : Finset I → Prop, (∀ D : Finset I, D.card = d →
      p*d.choose l ≤ (((D.powersetCard l).filter R).card:ℝ)) ∧
      ((((univ : Finset I).powersetCard l).filter R).card:ℝ) ≤
        (1+4*e)*p*(Fintype.card I).choose l := by
  let T := (univ : Finset I).powersetCard l
  let U := (univ : Finset C).powersetCard d
  obtain ⟨f,hf'⟩ := few_repeat T (M := M) (C := C)
    (fun A ha => by rw [(mem_powersetCard.mp ha).2]; exact le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl _)) hc)
    (lt_of_lt_of_le (by positivity) hc)
  have he1 : (1+e)*p ≤ 1 := by nlinarith
  have hf1 : (Fintype.card ↥U:ℝ) * exp (-(e^2*(p*d.choose l)/8)) ≤ e := by
    apply le_trans _ hf
    apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
    rw [Fintype.card_coe]
    unfold U
    rw [card_powersetCard,card_univ]
    exact_mod_cast Nat.choose_le_pow (Fintype.card C) d
  obtain ⟨s,hs,hcost⟩ := cheap_mark (fun D : ↥U => D.val.powersetCard l)
    (K := d.choose l) (fun D => by rw [card_powersetCard,(mem_powersetCard.mp D.property).2])
    T (image f) hp he1 he he' hf1
  refine ⟨chosen f s,?_,?_⟩
  · intro D hD
    by_cases hu : repeatAt f D
    · apply (repeated hD hd hu hp' hm).trans
      exact Nat.cast_le.mpr (card_le_card fun _ ha => mem_filter.mpr
        ⟨(mem_filter.mp ha).1,Or.inl (mem_filter.mp ha).2⟩)
    have hin : Set.InjOn f ↑D := Classical.byContradiction fun h => hu h
    have hd' : D.image f ∈ U :=
      mem_powersetCard.mpr ⟨subset_univ _,by rw [card_image_of_injOn hin,hD]⟩
    apply (hs ⟨D.image f,hd'⟩).trans
    apply Nat.cast_le.mpr
    apply (unique_color hin s l).trans
    exact card_le_card fun _ ha => mem_filter.mpr
      ⟨(mem_filter.mp ha).1,Or.inr (mem_filter.mp ha).2⟩
  have hrc : ((T.filter (repeatAt f)).card:ℝ) ≤ e*p*T.card := by
    apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hM : (0:ℝ) < M)
    rw [← mul_assoc]
    exact le_trans (by exact_mod_cast hf') (mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg _))
  have hsub : T.filter (chosen f s) ⊆ T.filter (repeatAt f) ∪ T.filter (fun A => s (A.image f)) :=
    fun _ ha => by
      obtain ⟨ha,hu⟩ := mem_filter.mp ha
      exact mem_union.mpr (hu.imp (fun h => mem_filter.mpr ⟨ha,h⟩) fun h => mem_filter.mpr ⟨ha,h⟩)
  apply (Nat.cast_le.mpr ((card_le_card hsub).trans (card_union_le ..))).trans
  rw [Nat.cast_add]
  apply (add_le_add hrc hcost).trans
  unfold T
  rw [card_powersetCard,card_univ]
  exact le_of_eq (by ring)

end Cube.Palette

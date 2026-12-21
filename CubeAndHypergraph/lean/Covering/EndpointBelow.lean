import Covering.Endpoint

/-! At or below the threshold the complement may contain all
rainbow edges of a balanced-random partition. -/
noncomputable section
open Finset Classical
namespace Covers.Partite
open Lower Law
variable {V W E : Type} [Fintype W] [DecidableEq W] [Fintype E] [Fintype V]
    [DecidableEq V] {r t : ℕ} {G : E → Finset W}

lemma section_size (T : Finset (Multiset V)) (hr : 0 < r)
    (h : ∀ a ∈ T, a.Nodup ∧ a.card = r) :
    ∃ f : V → Fin r, chance r * T.card ≤
      ((T.filter fun a => (a.map f).Nodup).card:ℝ) := by
  haveI : Nonempty (Fin r) := Fin.pos_iff_nonempty.mp hr
  let v := fun f : V → Fin r => (T.filter fun a => (a.map f).Nodup).card
  obtain ⟨f,hf,hf'⟩ := exists_max_image univ v univ_nonempty
  let Q := flat (V → Fin r)
  have hp (g : V → Fin r) : ∑ a ∈ T, bright a g ≤ (v f:ℝ) := by
    have hg : (v g:ℝ) ≤ v f := Nat.cast_le.mpr (hf' g (mem_univ _))
    apply le_trans _ hg
    unfold v
    rw [card_filter,Nat.cast_sum]
    exact sum_le_sum fun a _ => by by_cases he : (a.map g).Nodup <;> simp [bright,flag,he]
  refine ⟨f,le_trans ?_ (Q.le hp)⟩
  have e : Q.avg (fun g => ∑ a ∈ T, bright a g) = ∑ a ∈ T, Q.avg (bright a) := by
    simp only [avg,mul_sum]
    rw [sum_comm]
  rw [e]
  apply le_trans _ (sum_le_sum (s:=T) (fun a ha => basic (h a ha).1 (h a ha).2))
  rw [sum_const,nsmul_eq_mul,mul_comm]

lemma nonrainbow (hi : Function.Injective G) (hG : ∀ i, (G i).card = r)
    (he : t+best G r ≤ Fintype.card E) (f : V → Fin r) :
    covers (univ.image G) t ((complete V r).filter fun a => ¬ (a.map f).Nodup) := by
  intro g
  have hu := bound G (f ∘ g)
  have h := card_filter_add_card_filter_not (s:=univ)
    (fun i => ((G i).val.map (f ∘ g)).Nodup)
  rw [card_univ] at h
  unfold units at hu
  rw [filter_image,card_image_of_injective _ hi]
  apply le_trans _ (card_le_card (show
    (univ.filter fun i => ¬ ((G i).val.map (f ∘ g)).Nodup) ⊆ _ from ?_))
  · omega
  intro i hi'
  refine mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨in_complete.mpr
    ⟨Multiset.Nodup.map g.injective (G i).nodup, by rw [Multiset.card_map]; exact hG _⟩,?_⟩⟩
  rw [Multiset.map_map]
  exact (mem_filter.mp hi').2

theorem below (hr : 0 < r) (hi : Function.Injective G) (hG : ∀ i, (G i).card = r)
    (he : t+best G r ≤ Fintype.card E) :
    density (univ.image G) r t ≤ 1-chance r := by
  haveI : Nonempty (Fin r) := Fin.pos_iff_nonempty.mp hr
  have hp : 0 ≤ 1-chance r := by
    have h : chance r ≤ 1 := (probability (univ : Finset (Fin r))
      (by simp)).trans (Law.le _ fun _ => flag_one _)
    linarith
  apply ciSup_le
  intro n
  by_cases hn : r ≤ n
  swap
  · simpa only [ratio,Nat.choose_eq_zero_of_lt (lt_of_not_ge hn),Nat.cast_zero,div_zero] using hp
  let T := complete (Fin n) r
  obtain ⟨f,hf⟩ := section_size T hr (fun _ ha => in_complete.mp ha)
  have hs := min_opt _ _ _ _ (filter_subset (fun a : Multiset (Fin n) => ¬ (a.map f).Nodup) T) (nonrainbow hi hG he f)
  have hh := card_filter_add_card_filter_not (s:=T) (fun a => (a.map f).Nodup)
  have hc : T.card = n.choose r := (complete_card (V:=Fin n) r).trans (by rw [Fintype.card_fin])
  rw [ratio,div_le_iff₀ (Nat.cast_pos.mpr (Nat.choose_pos hn)),← hc]
  apply (Nat.cast_le.mpr hs).trans
  have hh' := congrArg (Nat.cast (R:=ℝ)) hh
  rw [Nat.cast_add] at hh'
  unfold T at *
  linarith only [hf,hh']

theorem endpoint (hr : 0 < r) (hi : Function.Injective G) (hG : ∀ i, (G i).card = r)
    (ht : t ≤ Fintype.card E) :
    density (univ.image G) r t = 1 ↔ Fintype.card E < t+best G r := by
  refine ⟨?_,above hr hi hG ht⟩
  intro h
  by_contra! he
  have hh := below hr hi hG he
  linarith [chance_pos hr]

end Covers.Partite

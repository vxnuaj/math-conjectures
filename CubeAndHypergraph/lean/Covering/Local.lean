import Covering.Tests

/-! Deterministic part of the repair argument. An undercovered row gives
too few selected anchors. Every other anchor has a large charge, which
contradicts the weighted incidence identity. -/
open Finset Classical
noncomputable section
namespace Cube

variable {I : Type} [Fintype I] [DecidableEq I] {q d l h b t : ℕ} [NeZero q]
    {P A : Cell I q} {D : Finset I} {x : I → Fin q}
    {V : Type} [AddCommGroup V] [DecidableEq V] [Binary V] {v : I → V}
    {s : Label V q → Bool} {p y a : ℝ}

lemma charge_sum (hq : 2 ≤ q) (hl : l ≤ D.card) (hp : 0 ≤ p)
    (ha : 0 ≤ a) (ha' : t ≤ D.card.choose l ∨ (D.card-l+1 : ℕ)*p ≤ a)
    (hf : ((row D x l).filter (pre v s)).card < t) :
    (∑ P ∈ row D x l, charge v D p s P) < (t:ℝ)*(1+a) := by
  have hb : bad v D x l ⊆ (row D x l).filter (pre v s) := fun _ h =>
    mem_filter.mpr ⟨(mem_filter.mp h).1,Or.inl (mem_filter.mp h).2⟩
  have hd := (card_le_card hb).trans_lt hf
  have h : (dirty v D x l).card * p ≤ (t:ℝ)*a := by
    rcases ha' with hk|he
    · rw [no_dirty hq hl (hd.trans_le hk),card_empty,Nat.cast_zero,zero_mul]; positivity
    calc
      _ ≤ ((t*(D.card-l+1):ℕ):ℝ)*p :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
          ((dirty_card hq).trans (Nat.mul_le_mul_right _ hd.le))) hp
      _ ≤ _ := by rw [Nat.cast_mul,mul_assoc]; gcongr
  unfold charge
  rw [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  have he : (∑ P ∈ row D x l, if Clean v D P then (0:ℝ) else p) =
      (dirty v D x l).card * p := by
    rw [dirty,← nsmul_eq_mul,← sum_const,sum_filter]
    simp
  rw [he]
  linarith [(show (((row D x l).filter (pre v s)).card:ℝ) < t from Nat.cast_lt.mpr hf)]

variable [Fintype V]

def picked (v : I → V) (d l h b : ℕ) (p y : ℝ) (s : Label V q → Bool) (A : Cell I q) :=
  pre v s A ∨ fires (lower v A) d l h b p y s

def Enough (q d l t h b : ℕ) (p y : ℝ) :=
  2 ≤ q ∧ l ≤ d ∧ h ≤ b ∧ 0 < size q d l h ∧ 0 ≤ p ∧ 0 ≤ y ∧
  ∃ a : ℝ, 0 ≤ a ∧ (t ≤ d.choose l ∨ (d-l+1 : ℕ)*p ≤ a) ∧
    (size q d l h:ℝ) * ((t:ℝ)*(1+a)) ≤ (size q d l h + 1 - (t:ℝ))*y

theorem local_cover (v : I → V) (s : Label V q → Bool) (D : Finset I) (x : I → Fin q)
    (he : Enough q D.card l t h b p y) :
    t ≤ ((row D x l).filter (picked v D.card l h b p y s)).card := by
  obtain ⟨hq,hl,hb,hz,hp,hy,a,ha,ha',hc⟩ := he
  let pick := picked v D.card l h b p y s
  let S := (part D x l h).filter (fun A => ¬pick A)
  let B := fun A => ∑ P ∈ cont D A l, weight q D.card h b (level D P) * charge v D p s P
  by_contra! hn
  have hpre : ((row D x l).filter (pre v s)).card < t := by
    apply lt_of_le_of_lt _ hn
    exact card_le_card (fun _ hi => mem_filter.mpr ⟨(mem_filter.mp hi).1,Or.inl (mem_filter.mp hi).2⟩)
  have hm : (size q D.card l h : ℝ)+1-(t:ℝ) ≤ S.card := by
    have he' : ((part D x l h).filter pick).card < t :=
      lt_of_le_of_lt (card_le_card fun _ hi => mem_filter.mpr
        ⟨(mem_part.mp (mem_filter.mp hi).1).1,(mem_filter.mp hi).2⟩) hn
    have he := card_filter_add_card_filter_not (s := part D x l h) pick
    rw [part_card] at he
    rw [sub_le_iff_le_add]
    exact_mod_cast (show size q D.card l h + 1 ≤ S.card + t by unfold S; omega)
  have hlow : (S.card:ℝ)*y ≤ ∑ A ∈ part D x l h, B A := by
    rw [← nsmul_eq_mul,← sum_const]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (filter_subset (fun A => ¬pick A) (part D x l h)) fun _ _ _ =>
      sum_nonneg fun _ _ => mul_nonneg weight_nn (charge_nn hp))
    apply sum_le_sum
    intro A hi
    obtain ⟨hi,hn⟩ := mem_filter.mp hi
    exact silent hp hi (fun hh => hn (Or.inr hh))
  have hup : (∑ A ∈ part D x l h, B A) <
      (size q D.card l h:ℝ) * ((t:ℝ)*(1+a)) := by
    rw [show (∑ A ∈ part D x l h, B A) = _ from incidence D x l hb (charge v D p s)]
    apply mul_lt_mul_of_pos_left _ (Nat.cast_pos.mpr hz)
    apply lt_of_le_of_lt _ (charge_sum hq hl hp ha ha' hpre)
    exact sum_le_sum fun _ _ => by split; exact le_rfl; exact charge_nn hp
  exact hup.not_ge ((hc.trans (mul_le_mul_of_nonneg_right hm hy)).trans hlow)

end Cube

/- Cycle cancellation before upper rounding. -/
import Msverify.ExternalInputs.DGG.Strict
import Msverify.ExternalInputs.CostTransfer

namespace Msverify.DGG
open CostTransfer
variable {V A : Type} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
  {u v : A → V} {f : A → ℝ} {I : Type*} [Fintype I] {s : V} {t : I → V} {d : I → ℝ} {D : ℝ}

omit [Fintype V] in
theorem tally {r z : V}
    (h : Relation.TransGen (C1.Edge (u ∘ (@Subtype.val _ fun a => 0 < f a))
      (v ∘ Subtype.val)) r z) :
    ∃ g : A → ℤ, (∀ a, 0 ≤ g a) ∧ (∀ a, 0 < g a → 0 < f a) ∧ (∃ a, 0 < g a) ∧
      ∀ w, div u v g w = endpointBalance r z 1 w := by
  induction h with
  | single h =>
    obtain ⟨⟨a,ha⟩,rfl,rfl⟩ := h
    refine ⟨addOnArc 0 a 1,fun b => ?_,fun b hb => ?_,⟨a,by simp [addOnArc]⟩,fun w => ?_⟩
    · simp [addOnArc]
      split <;> omega
    · by_cases he : b = a
      · exact he.symm ▸ ha
      simp [addOnArc,he] at hb
    rw [div_addOnArc]
    simp [div,endpointBalance,eq_comm (a := w)]
  | tail _ h ih =>
    obtain ⟨⟨a,ha⟩,rfl,rfl⟩ := h
    obtain ⟨g,hg,hp,_,hb⟩ := ih
    refine ⟨addOnArc g a 1,fun b => ?_,fun b hc => ?_,⟨a,?_⟩,fun w => ?_⟩
    · unfold addOnArc
      have := hg b
      split <;> omega
    · by_cases he : b = a
      · exact he.symm ▸ ha
      exact hp b (by simpa [addOnArc,he] using hc)
    · have := hg a
      simp [addOnArc]
      omega
    rw [div_addOnArc,hb]
    simp only [endpointBalance,Function.comp_apply,eq_comm (a := w)]
    ring

omit [Fintype V] [DecidableEq A] in
theorem shrink (h : FractionalMultiflow u v s t d f) (g : A → ℤ)
    (hg : ∀ a, 0 ≤ g a) (hp : ∀ a, 0 < g a → 0 < f a) (hne : ∃ a, 0 < g a)
    (hb : ∀ w, div u v g w = 0) :
    ∃ y : A → ℝ, FractionalMultiflow u v s t d y ∧ y ≤ f ∧
      (Finset.univ.filter fun a => 0 < y a).card <
      (Finset.univ.filter fun a => 0 < f a).card := by
  obtain ⟨b,hb'⟩ := hne
  obtain ⟨a,ha,hm⟩ := Finset.exists_min_image (Finset.univ.filter fun e => 0 < g e)
    (fun e => f e / (g e : ℝ)) ⟨b,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb'⟩⟩
  let δ := f a / (g a : ℝ)
  have ga := (Finset.mem_filter.mp ha).2
  have ga' : 0 < (g a : ℝ) := by exact_mod_cast ga
  have hd : 0 < δ := div_pos (hp a ga) ga'
  have le : edit f g δ ≤ f := fun e =>
    sub_le_self _ (mul_nonneg hd.le (by exact_mod_cast hg e : (0:ℝ) ≤ (g e : ℝ)))
  refine ⟨_,⟨fun e => ?_,fun w => (edit_balance hb f δ w).trans (h.2 w)⟩,le,?_⟩
  · rcases (hg e).eq_or_lt with he|he
    · simpa [edit,← he] using h.1 e
    exact sub_nonneg.mpr ((le_div_iff₀ (by exact_mod_cast he : 0 < (g e : ℝ))).mp
      (hm e (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩)))
  apply Finset.card_lt_card
  refine ⟨fun e he => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    (Finset.mem_filter.mp he).2.trans_le (le e)⟩,fun hn => ?_⟩
  have hpos := (Finset.mem_filter.mp (hn (Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,hp a ga⟩))).2
  simp [edit,δ,div_mul_cancel₀ _ ga'.ne'] at hpos

omit [Fintype V] in
theorem cancel (h : FractionalMultiflow u v s t d f) :
    ∃ y : A → ℝ, FractionalMultiflow u v s t d y ∧ y ≤ f ∧
      C1.Acyclic (u ∘ (@Subtype.val _ fun a => 0 < y a)) (v ∘ Subtype.val) := by
  classical
  induction hn : (Finset.univ.filter fun a => 0 < f a).card using Nat.strong_induction_on
      generalizing f with
  | h n ih =>
    by_cases ac : C1.Acyclic (u ∘ (@Subtype.val _ fun a => 0 < f a)) (v ∘ Subtype.val)
    · exact ⟨f,h,le_rfl,ac⟩
    unfold C1.Acyclic at ac
    push Not at ac
    obtain ⟨w,hw⟩ := ac
    obtain ⟨g,hg,hp,hne,hb⟩ := tally hw
    obtain ⟨y,hy,le,lt⟩ := shrink h g hg hp hne (fun z => by rw [hb]; simp [endpointBalance])
    obtain ⟨z,hz,le',ac'⟩ := ih _ (lt.trans_eq hn) hy rfl
    exact ⟨z,hz,le'.trans le,ac'⟩

theorem general (ht : ∀ i, t i ≠ s) (hd : ∀ i, 0 < d i) (hD : 0 < D)
    (hd' : ∀ i, d i ≤ D) (hf : FractionalMultiflow u v s t d f) :
    ∃ P : Routing u v s t, ∀ a, routingLoad u v d P a < f a + D ∧
      (f a = 0 → routingLoad u v d P a = 0) := by
  obtain ⟨y,hy,le,ac⟩ := cancel hf
  let p (a) := 0 < y a
  have hz (a) (h : ¬p a) : y a = 0 := le_antisymm (not_lt.mp h) (hy.1 _)
  have h' : FractionalMultiflow (u ∘ (@Subtype.val _ p)) (v ∘ Subtype.val)
      s t d (y ∘ Subtype.val) :=
    ⟨fun a => hy.1 a.val,fun w => (restrict_div p u v y hz w).trans (hy.2 w)⟩
  obtain ⟨P,hP⟩ := strict ((C1.ranked_iff_acyclic _ _).mpr ac) ht hd hD hd' h'
  let Q : Routing u v s t := fun i => liftPath (P i)
  refine ⟨Q,fun a => ?_⟩
  by_cases hp : p a
  · have hh : routingLoad u v d Q a =
        routingLoad (u ∘ (@Subtype.val _ p)) (v ∘ Subtype.val) d P ⟨a,hp⟩ := by
      unfold routingLoad
      exact Finset.sum_congr rfl (fun i _ => by rw [show (Q i).flow a = _ from
        lift_present (P i) ⟨a,hp⟩])
    rw [hh]
    exact ⟨(hP ⟨a,hp⟩).1.trans_le (add_le_add (le a) (le_refl D)),
      fun h0 => ((show 0 < y a from hp).not_ge ((le a).trans_eq h0)).elim⟩
  have hh : routingLoad u v d Q a = 0 := Finset.sum_eq_zero fun i _ => by
    rw [show (Q i).flow a = 0 from lift_absent (P i) hp,Int.cast_zero,mul_zero]
  rw [hh]
  exact ⟨add_pos_of_nonneg_of_pos (hf.1 _) hD,fun _ => rfl⟩


end Msverify.DGG

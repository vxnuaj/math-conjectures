/- In a stalled state every arc entering the protected region is small. -/
import Msverify.ExternalInputs.Confluent.State
namespace Msverify.Confluent
open DGG
variable {V A I : Type*} [Fintype V] [Fintype A] [Fintype I]
    [DecidableEq V] [DecidableEq A] [DecidableEq I]
    {u v : A → V} {t : I → V} {f : A → ℝ} {d : I → ℝ} {U : V → Prop}
    {ρ : V → ℕ} {D : ℝ} {upper : Bool} {i : I} {a : A}

omit [Fintype V] [DecidableEq A] [DecidableEq I] in
theorem protect (h : State u v t d D f U) (no : Stuck v t d f U) :
    State u v t d D f (Marked u v f) ∧ (∀ w, U w → Marked u v f w) ∧
    Stuck v t d f (Marked u v f) := by
  have sub (w) (hw : U w) : Marked u v f w := ⟨U,hw,h.unary,h.down⟩
  have old (i) (he : Excess v f (t i) (d i)) : U (t i) := by
    obtain ⟨a,ha,hf⟩ := he
    by_contra hu
    exact no i a ⟨ha,hf.le,fun h' => (hu (ha ▸ h')).elim⟩
  refine ⟨⟨h.pos,h.limit,h.nonneg,h.available,marked_down,marked_unary,
    fun i _ he => h.sink i (old _ he) he,?_⟩,sub,?_⟩
  · intro w _ i j hi hj hi' hj'
    subst w
    exact h.unique _ (old i hi') _ _ rfl hj hi' hj'
  · intro i a hs
    exact no i a ⟨hs.1,hs.2.1,fun hu => hs.2.2 (sub _ hu)⟩

omit [Fintype V] [DecidableEq A] [DecidableEq I] in
theorem incoming_bound (h : State u v t d D f U) (a : A) :
    f a ≤ (∑ b ∈ Finset.univ.filter (fun e => u e = v a), f b) +
      ∑ i, Need t d i (v a) := by
  have hv := h.available (v a)
  unfold supply div at hv
  have hm : a ∈ Finset.univ.filter fun b => v b = v a := by simp
  have he := Finset.single_le_sum (f := f) (fun b _ => h.nonneg b) hm
  linarith

omit [Fintype V] [DecidableEq A] [DecidableEq I] in
theorem large_at_sink (h : State u v t d D f U) (no : Stuck v t d f U)
    (ha : 0 < f a) (hu : U (v a)) (sink : ∀ b, u b = v a → f b ≤ 0) :
    ∃ i, t i = v a ∧ f a < d i := by
  have hh := incoming_bound h a
  rw [Finset.sum_eq_zero (fun b hb =>
    le_antisymm (sink b (Finset.mem_filter.mp hb).2) (h.nonneg b)),zero_add] at hh
  by_contra! hn
  have irr (i) (he : t i = v a) : d i < f a :=
    (hn i he).lt_of_ne (fun eq => no i a ⟨he.symm,eq.le,fun _ => eq.symm⟩)
  obtain ⟨i,_,hp⟩ := (Finset.sum_pos_iff_of_nonneg (fun j _ => show 0 ≤ Need t d j (v a) by
    unfold Need; split; exact (h.pos _).le; exact le_rfl)).mp (ha.trans_le hh)
  have he : t i = v a := by by_contra ne; simp [Need,ne] at hp
  have hi := irr i he
  rw [Finset.sum_eq_single i] at hh
  · exact hi.not_ge (by simpa [Need,he] using hh)
  · intro j _ hji
    unfold Need
    split
    · rename_i he'
      exact (hji (h.unique _ hu j i he' he ⟨a,rfl,irr _ he'⟩ ⟨a,rfl,hi⟩)).elim
    rfl
  simp

omit [Fintype V] [DecidableEq A] [DecidableEq I] in
theorem protected_bound (hr : ∀ a, ρ (u a) < ρ (v a))
    (h : State u v t d D f U) (no : Stuck v t d f U) (a) (ha : 0 < f a) (hu : U (v a)) :
    f a < D := by
  classical
  by_contra! hD
  let E := Finset.univ.filter fun b => 0 < f b ∧ U (v b) ∧ D ≤ f b
  obtain ⟨b,hb,hm⟩ := Finset.exists_max_image E (fun c => ρ (v c))
    ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha,hu,hD⟩⟩
  obtain ⟨_,hp,hv,he⟩ := Finset.mem_filter.mp hb
  have irr (i) (hi : t i = v b) : Excess v f (t i) (d i) :=
    ⟨b,hi.symm,((h.limit i).trans he).lt_of_ne
      (fun eq => no i b ⟨hi.symm,eq.le,fun _ => eq.symm⟩)⟩
  by_cases out : ∃ c, u c = v b ∧ 0 < f c
  · obtain ⟨c,hc,hq⟩ := out
    have empty (i) : Need t d i (v b) = 0 := by
      unfold Need
      split
      · rename_i hi
        exact (hq.ne' (h.sink i (hi.symm ▸ hv) (irr i hi) c (hc.trans hi.symm))).elim
      rfl
    have hh := incoming_bound h b
    simp only [empty,Finset.sum_const_zero,add_zero] at hh
    rw [Finset.sum_eq_single_of_mem c (by simp [hc])] at hh
    · exact (hm c (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hq,h.down _ hq
        (hc.symm ▸ hv),he.trans hh⟩)).not_gt (hc ▸ hr c)
    intro e hmem hne
    refine le_antisymm (le_of_not_gt fun hpos => ?_) (h.nonneg _)
    exact hne (h.unary _ hv _ _ (Finset.mem_filter.mp hmem).2 hc hpos hq)
  push Not at out
  obtain ⟨i,_,hi⟩ := large_at_sink h no hp hv out
  exact hi.not_ge ((h.limit i).trans he)

end Msverify.Confluent


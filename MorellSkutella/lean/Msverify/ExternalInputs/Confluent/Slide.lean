/- Move a full demand upstream without changing the implied supplies. -/
import Msverify.ExternalInputs.Confluent.Restore
import Msverify.ExternalInputs.Confluent.Paths
namespace Msverify.Confluent
open DGG
variable {V A I : Type*} [Fintype V] [Fintype A] [Fintype I]
    [DecidableEq V] [DecidableEq A] [DecidableEq I]
    {u v : A → V} {t : I → V} {f : A → ℝ} {d : I → ℝ} {U : V → Prop}
    {ρ : V → ℕ} {D : ℝ} {upper : Bool} {i : I} {a : A}

omit [Fintype V] in
theorem slide_balance (u : A → V) (h : Slide v t d f U i a) (w : V) :
    supply u v (Function.update t i (u a)) d (peel f a (d i)) w = supply u v t d f w := by
  have he : (∑ j, Need (Function.update t i (u a)) d j w) - ∑ j, Need t d j w =
      (if u a = w then d i else 0) - if v a = w then d i else 0 := by
    rw [← Finset.sum_sub_distrib,Finset.sum_eq_single i]
    · simp [Need,h.1]
    · intro j _ hj
      simp [Need,hj]
    · simp
  rw [supply,supply,peel_div]
  linarith

omit [Fintype V] in
theorem slide_state (h : State u v t d D f U) (hs : Slide v t d f U i a) :
    State u v (Function.update t i (u a)) d D (peel f a (d i)) U := by
  have hd := h.pos
  have nn : ∀ b, 0 ≤ peel f a (d i) b := by
    intro b
    by_cases he : b = a
    · subst b
      simpa [peel] using sub_nonneg.mpr hs.2.1
    simpa [peel,he] using h.nonneg b
  have less : ∀ e, peel f a (d i) e ≤ f e := peel_le hd
  have orig (w b) (he : Excess v (peel f a (d i)) w b) : Excess v f w b := by
    obtain ⟨e,h1,h2⟩ := he
    exact ⟨e,h1,h2.trans_le (less e)⟩
  have ha := (hd i).trans_le hs.2.1
  have fresh (w) (hw : U w) (j) (hj : Function.update t i (u a) j = w)
      (he : Excess v f w (d j)) : j = i ∨ (t j = w ∧ u a ≠ w) := by
    by_cases hji : j = i
    · exact Or.inl hji
    rw [Function.update_of_ne hji] at hj
    refine Or.inr ⟨hj, fun hwa => ?_⟩
    subst w
    exact ha.ne' (h.sink j hw he a hwa)
  refine ⟨hd,h.limit,nn,fun w => by rw [slide_balance u hs]; exact h.available w, fun e hp => h.down e (hp.trans_le (less e)),
    fun w hw e b he hb hp hq => h.unary w hw e b he hb (hp.trans_le (less e))
      (hq.trans_le (less b)), ?_, ?_⟩
  · intro j hw he e hue
    by_cases hji : j = i
    · subst j
      rw [Function.update_self] at hw hue
      by_cases hp : 0 < f e
      · have ee := h.unary _ hw e a hue rfl hp ha
        subst e
        simp [peel,hs.2.2 (h.down a ha hw)]
      exact le_antisymm ((less e).trans (not_lt.mp hp)) (nn e)
    rw [Function.update_of_ne hji] at hw hue he
    exact le_antisymm ((less e).trans_eq (h.sink j hw (orig _ _ he) _ hue))
      (nn e)
  · intro w hw j k hj hk ej ek
    have ej' := orig _ _ ej
    have ek' := orig _ _ ek
    rcases fresh w hw j hj ej' with rfl|⟨hj',hn⟩ <;>
      rcases fresh w hw k hk ek' with rfl|⟨hk',hn'⟩
    · rfl
    · exact (hn' (by simpa using hj)).elim
    · exact (hn (by simpa using hk)).elim
    exact h.unique _ hw j k hj' hk' ej' ek'



theorem slide {n : ℕ} (hr : ∀ e, ρ (u e) < ρ (v e))
    (ih : Smaller u v I D ρ upper n) (hn : size ρ t f ≤ n) (h : State u v t d D f U)
    (i a) (hs : Slide v t d f U i a) : Result u v t d D f U upper := by
  obtain ⟨g,hg⟩ := ih _ _ _ _ ((peel_size hr h.pos hs).trans_le hn) (slide_state h hs)
  let p (j) := if j = i then d i else 0
  refine restore (p := p) hg ((h.pos i).trans_le hs.2.1) ?_ ?_ ?_ ?_
    (fun hu => ⟨hs.2.2 hu,h.limit _⟩)
  · intro j
    unfold p
    split
    · exact (h.pos _).le
    exact le_rfl
  · simp [p]
  · intro j hp
    have hji : j = i := by by_contra he; simp [p,he] at hp
    subst j
    apply out_zero (t := u a) ⟨ρ,hr⟩ (hg.nonneg i)
    intro w hw
    simpa [Need,Ne.symm hw] using hg.localSupply i w
  intro j w
  have hv := hg.localSupply j w
  by_cases hji : j = i
  · subst j
    simp only [Need,Function.update_self] at hv
    simp only [Need,p,if_pos rfl,hs.1]
    linarith
  simpa [Need,p,hji] using hv


end Msverify.Confluent


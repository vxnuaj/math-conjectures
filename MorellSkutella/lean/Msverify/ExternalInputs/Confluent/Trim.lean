/- A protected sink with only one positive entry can cover the rest locally. -/
import Msverify.ExternalInputs.Confluent.Protected
import Msverify.ExternalInputs.Confluent.Slide
namespace Msverify.Confluent
open DGG
variable {V A I : Type*} [Fintype V] [Fintype A] [Fintype I]
    [DecidableEq V] [DecidableEq A] [DecidableEq I]
    {u v : A → V} {t : I → V} {f : A → ℝ} {d : I → ℝ} {U : V → Prop}
    {ρ : V → ℕ} {D : ℝ} {upper : Bool} {i : I} {a : A}

omit [Fintype V] [DecidableEq A] in
theorem trim_state (h : State u v t d D f U) (ha : 0 < f a)
    (one : ∀ b, b ≠ a → v b = v a → f b ≤ 0) (hi : t i = v a) (hlt : f a < d i) :
    State u v t (Function.update d i (f a)) D f U := by
  let d' := Function.update d i (f a)
  have hd (j) : 0 < d' j := by
    by_cases he : j = i
    · simpa [d',he] using ha
    simpa [d',he] using h.pos j
  have le (j) : d' j ≤ d j := by
    by_cases he : j = i
    · simpa [d',he] using hlt.le
    simp [d',he]
  have orig (j) (hx : Excess v f (t j) (d' j)) : Excess v f (t j) (d j) := by
    by_cases he : j = i
    · subst j
      obtain ⟨b,hb,hp⟩ := hx
      simp only [d',Function.update_self] at hp
      by_cases he : b = a
      · subst b
        exact (hp.ne rfl).elim
      exact ((one b he (hb.trans hi)).not_gt (ha.trans hp)).elim
    simpa [d',he] using hx
  refine ⟨hd,fun j => (le j).trans (h.limit _),h.nonneg,?_,h.down,h.unary,
    fun j hU hj => h.sink j hU (orig _ hj),?_⟩
  · intro w
    by_cases hw : w = v a
    · subst w
      change 0 ≤ div u v f (v a) + ∑ j, Need t d' j (v a)
      have he : (∑ b ∈ Finset.univ.filter (fun b => v b = v a), f b) = f a := by
        apply Finset.sum_eq_single_of_mem a (by simp)
        intro b hb hn
        exact le_antisymm (one _ hn (Finset.mem_filter.mp hb).2) (h.nonneg _)
      have hp : f a ≤ ∑ j, Need t d' j (v a) := by
        calc
          _ = Need t d' i (v a) := by simp [Need,d',hi]
          _ ≤ _ := Finset.single_le_sum (f := fun j => Need t d' j (v a)) (fun j _ => by
            unfold Need; split; exact (hd _).le; exact le_rfl) (Finset.mem_univ i)
      rw [div,he]
      have hh : 0 ≤ ∑ b ∈ Finset.univ.filter (fun b => u b = v a), f b :=
        Finset.sum_nonneg fun b _ => h.nonneg b
      linarith
    have eq (j) : Need t d' j w = Need t d j w := by
      by_cases hj : j = i
      · simp [Need,hj,hi,Ne.symm hw]
      simp [Need,d',hj]
    change 0 ≤ supply u v t d' f w
    simpa only [supply,eq] using h.available w
  · intro w hw j k hj hk ej ek
    apply h.unique w hw j k hj hk
    · rw [← hj] at ej ⊢
      exact orig _ ej
    rw [← hk] at ek ⊢
    exact orig _ ek

omit [Fintype V] [DecidableEq A] [DecidableEq I] in
theorem grow {d' : I → ℝ} (h : ∀ j, d' j ≤ d j)
    (sol : Result u v t d' D f U upper) : Result u v t d D f U upper := by
  obtain ⟨g,hg⟩ := sol
  refine ⟨g,hg.nonneg,hg.confluent,?_,hg.div_eq,hg.zero,hg.above,hg.cap,hg.below⟩
  intro j w
  apply (hg.localSupply j w).trans
  apply add_le_add le_rfl
  unfold Need
  split
  · exact h _
  exact le_rfl

theorem trim {n : ℕ} (hr : ∀ e, ρ (u e) < ρ (v e))
    (ih : Smaller u v I D ρ upper n) (hn : size ρ t f ≤ n) (h : State u v t d D f U)
    (no : Stuck v t d f U) (ha : 0 < f a) (hu : U (v a))
    (sink : ∀ b, u b = v a → f b ≤ 0)
    (one : ∀ b, b ≠ a → v b = v a → f b ≤ 0) : Result u v t d D f U upper := by
  obtain ⟨i,hi,he⟩ := large_at_sink h no ha hu sink
  have h' := trim_state h ha one hi he
  apply grow _ (slide hr ih hn h' i a ⟨hi.symm,by simp,by simp⟩)
  intro j
  by_cases hj : j = i
  · simpa [hj] using he.le
  simp [hj]

end Msverify.Confluent


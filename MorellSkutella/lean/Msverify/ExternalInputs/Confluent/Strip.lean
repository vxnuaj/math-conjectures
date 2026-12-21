/- A source with one positive exit can be contracted for one induction step. -/
import Msverify.ExternalInputs.Confluent.Restore
namespace Msverify.Confluent
open DGG
variable {V A I : Type*} [Fintype V] [Fintype A] [Fintype I]
    [DecidableEq V] [DecidableEq A] [DecidableEq I]
    {u v : A → V} {t : I → V} {f : A → ℝ} {d : I → ℝ} {U : V → Prop}
    {ρ : V → ℕ} {D : ℝ} {upper : Bool} {i : I} {a : A}

omit [Fintype V] [DecidableEq I] in
theorem strip_state (h : State u v t d D f U)
    (none : ∀ b, v b = u a → f b ≤ 0) :
    State u v t d D (peel f a (f a)) U := by
  have less (b) : peel f a (f a) b ≤ f b := by
    by_cases he : b = a <;> simp [peel,he,h.nonneg]
  have nn (b) : 0 ≤ peel f a (f a) b := by
    by_cases he : b = a <;> simp [peel,he,h.nonneg]
  have orig (w b) (he : Excess v (peel f a (f a)) w b) : Excess v f w b := by
    obtain ⟨e,h1,h2⟩ := he
    exact ⟨e,h1,h2.trans_le (less e)⟩
  refine ⟨h.pos,h.limit,nn,?_,fun b hp => h.down b (hp.trans_le (less b)),
    fun w hw b c hb hc hp hq => h.unary w hw b c hb hc (hp.trans_le (less b))
      (hq.trans_le (less c)),?_,?_⟩
  · intro w
    by_cases he : u a = w
    · subst w
      unfold supply div
      have h0 : ∀ b ∈ Finset.univ.filter (fun b => v b = u a), peel f a (f a) b = 0 :=
        fun b hb => le_antisymm ((less b).trans (none b (Finset.mem_filter.mp hb).2)) (nn b)
      rw [Finset.sum_eq_zero h0,sub_zero]
      apply add_nonneg (Finset.sum_nonneg fun b _ => nn b)
      apply Finset.sum_nonneg
      intro i _
      unfold Need
      split
      · exact (h.pos _).le
      exact le_rfl
    rw [supply,peel_div,if_neg he]
    have hw := h.available w
    unfold supply at hw
    split <;> linarith [h.nonneg a]
  · intro i hw he b hb
    exact le_antisymm ((less b).trans_eq (h.sink i hw (orig _ _ he) b hb)) (nn b)
  intro w hw i j hi hj ei ej
  exact h.unique _ hw i j hi hj (orig _ _ ei) (orig _ _ ej)

omit [Fintype V] [Fintype A] [DecidableEq A] [DecidableEq I] [DecidableEq V] in
theorem portion (b : I → ℝ) (hb : ∀ i, 0 ≤ b i) {q : ℝ} (hp : 0 < q) (hq : q ≤ ∑ i, b i) :
    ∃ p : I → ℝ, (∀ i, 0 ≤ p i) ∧ (∑ i, p i = q) ∧ ∀ i, p i ≤ b i := by
  let r := q / ∑ i, b i
  have hpos := hp.trans_le hq
  have hr : r ≤ 1 := (div_le_one hpos).mpr hq
  refine ⟨fun i => r * b i, fun i => mul_nonneg (div_nonneg hp.le hpos.le) (hb i),
    ?_,fun i => mul_le_of_le_one_left (hb i) hr⟩
  rw [← Finset.mul_sum,div_mul_cancel₀ _ hpos.ne']

omit [Fintype V] [DecidableEq I] in
theorem strip (hr : ∀ e, ρ (u e) < ρ (v e))
    (ih : Smaller u v I D ρ upper (size ρ t f)) (h : State u v t d D f U)
    (ha : 0 < f a) (hD : f a < D)
    (only : OneOut u f (u a)) (none : ∀ b, v b = u a → f b ≤ 0) :
    Result u v t d D f U upper := by
  have lt : size ρ t (peel f a (f a)) < size ρ t f := by
    apply Nat.add_lt_add_left
    apply Finset.card_lt_card
    constructor
    · intro b hb
      have hp := (Finset.mem_filter.mp hb).2
      by_cases h' : b = a
      · simp [peel,h'] at hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa [peel,h'] using hp⟩
    intro sub
    have hp := (Finset.mem_filter.mp (sub (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩))).2
    simp [peel] at hp
  obtain ⟨g,hg⟩ := ih _ _ _ _ lt (strip_state h none)
  have ne : u a ≠ v a := fun e => (hr a).ne (congrArg ρ e)
  have hh : f a ≤ ∑ i, (div u v (g i) (v a) + Need t d i (v a)) := by
    rw [hg.split,supply,peel_div,if_neg ne,if_pos rfl]
    have h1 := h.available (v a)
    unfold supply at h1
    linarith
  obtain ⟨p,hn,hs,hle⟩ := portion _ (fun i => hg.localSupply i (v a)) ha hh
  apply restore hg ha hn hs _ _ (fun _ => ⟨rfl,hD.le⟩)
  · intro i _ b hb
    apply hg.zero
    by_cases hp : 0 < f b
    · simp [peel,only b a hb rfl hp ha]
    have hne : b ≠ a := fun e => hp (e.symm ▸ ha)
    simp [peel,hne,le_antisymm (not_lt.mp hp) (h.nonneg b)]
  intro i w
  by_cases he : v a = w
  · subst w
    rw [if_neg ne,if_pos rfl]
    linarith [hle i]
  rw [if_neg he]
  split <;> linarith [hg.localSupply i w,hn i]

end Msverify.Confluent


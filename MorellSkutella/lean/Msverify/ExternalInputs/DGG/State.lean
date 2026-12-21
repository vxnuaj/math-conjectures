/- Strict one-sided rounding. Protected heads and moving demands. -/
import Msverify.ExternalInputs.DGG.Alternating

namespace Msverify.DGG
variable {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
  {u v : A → V} {f : A → ℝ} {U : V → Prop}
variable {I : Type*} [Fintype I] [DecidableEq I] {s : V} {t : I → V} {d : I → ℝ} {D : ℝ}
  {ρ : V → ℕ}

def OneOut (u : A → V) (f : A → ℝ) (w : V) : Prop :=
  ∀ a b, u a = w → u b = w → 0 < f a → 0 < f b → a = b

def Excess (v : A → V) (f : A → ℝ) (w : V) (b : ℝ) : Prop :=
  ∃ a, v a = w ∧ b < f a

structure Valid (u v : A → V) (s : V) (t : I → V) (d : I → ℝ) (f : A → ℝ)
    (U : V → Prop) : Prop where
  flow : FractionalMultiflow u v s t d f
  down : ∀ a, 0 < f a → U (u a) → U (v a)
  unary : ∀ w, U w → OneOut u f w
  sink : ∀ i, U (t i) → Excess v f (t i) (d i) → ∀ a, u a = t i → f a = 0
  unique : ∀ w, U w → ∀ i j, t i = w → t j = w →
    Excess v f w (d i) → Excess v f w (d j) → i = j

def Slide (v : A → V) (t : I → V) (d : I → ℝ) (f : A → ℝ)
    (U : V → Prop) (i : I) (a : A) : Prop :=
  v a = t i ∧ d i ≤ f a ∧ (U (v a) → f a = d i)

def Load (d : I → ℝ) (g : I → A → ℤ) (a : A) := ∑ i, d i * g i a

def Rounded (u v : A → V) (s : V) (t : I → V) (d : I → ℝ) (D : ℝ)
    (f : A → ℝ) (U : V → Prop) : Prop :=
  ∃ g : I → A → ℤ, (∀ i a, 0 ≤ g i a) ∧
    (∀ i w, div u v (g i) w = endpointBalance s (t i) 1 w) ∧
    (∀ a, f a = 0 → Load d g a = 0) ∧
    (∀ a, Load d g a < f a + D) ∧
    ∀ a, U (v a) → Load d g a ≤ D

noncomputable def size (ρ : V → ℕ) (t : I → V) (f : A → ℝ) : ℕ :=
  (∑ i, ρ (t i)) + (Finset.univ.filter fun a => 0 < f a).card

noncomputable def peel (f : A → ℝ) (a : A) (b : ℝ) (e : A) :=
  f e - if e = a then b else 0

variable {i : I} {a : A}

omit [Fintype V] [DecidableEq V] [Fintype A] [Fintype I] [DecidableEq I] in
theorem peel_le (hd : ∀ i, 0 < d i) (e : A) : peel f a (d i) e ≤ f e := by
  unfold peel
  split <;> linarith [hd i]

omit [Fintype V] in
theorem peel_flow (h : Valid u v s t d f U) (hs : Slide v t d f U i a) :
    FractionalMultiflow u v s (Function.update t i (u a)) d (peel f a (d i)) := by
  constructor
  · intro e
    by_cases he : e = a
    · subst e
      simpa [peel] using sub_nonneg.mpr hs.2.1
    simpa [peel,he] using h.flow.1 e
  intro w
  have diff : multiflowBalance s t d w -
      multiflowBalance s (Function.update t i (u a)) d w =
      (if u a = w then d i else 0) - if v a = w then d i else 0 := by
    unfold multiflowBalance
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
    · simp only [Function.update_self, realEndpointBalance, ← hs.1, eq_comm (a := w)]
      ring
    · intro j _ hj
      simp [hj]
    · simp
  rw [← h.flow.2] at diff
  simp [div,peel,Finset.sum_sub_distrib] at diff ⊢
  linarith

omit [Fintype V] in
theorem peel_valid (hd : ∀ i, 0 < d i) (h : Valid u v s t d f U) (hs : Slide v t d f U i a) :
    Valid u v s (Function.update t i (u a)) d (peel f a (d i)) U := by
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
  refine ⟨peel_flow h hs, fun e hp => h.down e (hp.trans_le (less e)),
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
      exact le_antisymm ((less e).trans (not_lt.mp hp)) ((peel_flow h hs).1 e)
    rw [Function.update_of_ne hji] at hw hue he
    exact le_antisymm ((less e).trans_eq (h.sink j hw (orig _ _ he) _ hue))
      ((peel_flow h hs).1 e)
  · intro w hw j k hj hk ej ek
    have ej' := orig _ _ ej
    have ek' := orig _ _ ek
    rcases fresh w hw j hj ej' with rfl|⟨hj',hn⟩ <;>
      rcases fresh w hw k hk ek' with rfl|⟨hk',hn'⟩
    · rfl
    · exact (hn' (by simpa using hj)).elim
    · exact (hn (by simpa using hk)).elim
    exact h.unique _ hw j k hj' hk' ej' ek'


omit [Fintype V] [DecidableEq V] in
theorem peel_size (hr : ∀ e, ρ (u e) < ρ (v e)) (hd : ∀ i, 0 < d i) (hs : Slide v t d f U i a) :
    size ρ (Function.update t i (u a)) (peel f a (d i)) < size ρ t f := by
  have lt : ∑ j, ρ (Function.update t i (u a) j) < ∑ j, ρ (t j) := by
    apply Finset.sum_lt_sum
    · intro j _
      by_cases h : j = i
      · subst j
        simpa [← hs.1] using (hr a).le
      simp [h]
    exact ⟨i,Finset.mem_univ _,by simpa [← hs.1] using hr a⟩
  apply Nat.add_lt_add_of_lt_of_le lt
  apply Finset.card_le_card
  intro e he
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2.trans_le (peel_le hd _)⟩

omit [Fintype V] in
theorem restore (hd : ∀ i, 0 < d i) (hd' : ∀ i, d i ≤ D) (hs : Slide v t d f U i a)
    (hr : Rounded u v s (Function.update t i (u a)) d D (peel f a (d i)) U) :
    Rounded u v s t d D f U := by
  obtain ⟨g,hg,hb,h0,hlt,hu⟩ := hr
  let G := Function.update g i (addOnArc (g i) a 1)
  have eq (e) : Load d G e = Load d g e + if e = a then d i else 0 := by
    rw [← sub_eq_iff_eq_add']
    unfold Load
    rw [← Finset.sum_sub_distrib,Finset.sum_eq_single i]
    · by_cases h : e = a <;> simp [G,addOnArc,h]
      ring
    · intro j _ hj
      simp [G,hj]
    · simp
  refine ⟨G,fun j e => ?_,fun j w => ?_,fun e he => ?_,fun e => ?_,fun e he => ?_⟩
  · by_cases h : j = i
    · subst j
      simp only [G,Function.update_self,addOnArc]
      split <;> have := hg i e <;> omega
    simpa [G,h] using hg j e
  · by_cases h : j = i
    · subst j
      simp only [G,Function.update_self,div_addOnArc,hb,endpointBalance,← hs.1,eq_comm (a := w)]
      split_ifs <;> omega
    simpa [G,h] using hb j w
  · have hn : e ≠ a := by
      rintro rfl
      exact (hd i).not_ge (hs.2.1.trans_eq he)
    rw [eq,h0 _ (by simp [peel,he,hn]),if_neg hn,add_zero]
  · rw [eq]
    have := hlt e
    unfold peel at this
    linarith
  · rw [eq]
    by_cases h : e = a
    · subst e
      rw [h0 _ (by simp [peel,hs.2.2 he]),if_pos rfl,zero_add]
      exact hd' _
    simpa [h] using hu _ he

omit [Fintype V] in
theorem slide_step {n : ℕ} (hr : ∀ e, ρ (u e) < ρ (v e))
    (hd : ∀ i, 0 < d i) (hd' : ∀ i, d i ≤ D)
    (ih : ∀ t' f' U', size ρ t' f' < n → Valid u v s t' d f' U' → Rounded u v s t' d D f' U')
    (hn : size ρ t f ≤ n) (h : Valid u v s t d f U) (hs : Slide v t d f U i a) :
    Rounded u v s t d D f U :=
  restore hd hd' hs (ih _ _ _ ((peel_size hr hd hs).trans_le hn) (peel_valid hd h hs))


end Msverify.DGG

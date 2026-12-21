/- Expand protection only between terminal moves. -/
import Msverify.ExternalInputs.DGG.State

namespace Msverify.DGG
variable {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
  {u v : A → V} {f : A → ℝ} {U : V → Prop}
variable {I : Type*} [Fintype I] [DecidableEq I] {s : V} {t : I → V} {d : I → ℝ} {D : ℝ}
  {ρ : V → ℕ}

/-- Union of all forward-closed unary sets. -/
def Marked (u v : A → V) (f : A → ℝ) (w : V) :=
  ∃ P : V → Prop, P w ∧ (∀ z, P z → OneOut u f z) ∧
    ∀ a, 0 < f a → P (u a) → P (v a)

omit [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A] in
theorem marked_down (a : A) (ha : 0 < f a) (h : Marked u v f (u a)) :
    Marked u v f (v a) := by
  obtain ⟨P,hp,h1,h2⟩ := h
  exact ⟨P,h2 a ha hp,h1,h2⟩

omit [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A] in
theorem marked_unary (w : V) (h : Marked u v f w) : OneOut u f w := by
  obtain ⟨P,hp,h1,_⟩ := h
  exact h1 w hp

omit [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A] in
theorem mark (w : V) (hw : OneOut u f w)
    (hout : ∀ a, u a = w → 0 < f a → Marked u v f (v a)) :
    Marked u v f w := by
  refine ⟨fun z => z = w ∨ Marked u v f z, Or.inl rfl, fun z h => ?_, fun a ha h => ?_⟩
  · exact h.elim (fun e => e.symm ▸ hw) (marked_unary z)
  exact Or.inr (h.elim (fun e => hout a e ha) (marked_down _ ha))

def Stuck (v : A → V) (t : I → V) (d : I → ℝ) (f : A → ℝ) (U : V → Prop) :=
  ∀ i a, ¬Slide v t d f U i a

omit [Fintype V] [DecidableEq A] [DecidableEq I] in
theorem protect (h : Valid u v s t d f U) (no : Stuck v t d f U) :
    Valid u v s t d f (Marked u v f) ∧ (∀ w, U w → Marked u v f w) ∧
    Stuck v t d f (Marked u v f) := by
  have sub (w) (hw : U w) : Marked u v f w := ⟨U,hw,h.unary,h.down⟩
  have old (i) (he : Excess v f (t i) (d i)) : U (t i) := by
    obtain ⟨a,ha,hf⟩ := he
    by_contra hu
    exact no i a ⟨ha,hf.le,fun h' => (hu (ha ▸ h')).elim⟩
  refine ⟨⟨h.flow,marked_down,marked_unary,fun i _ he => h.sink i (old _ he) he,?_⟩,sub,?_⟩
  · intro w _ i j hi hj hi' hj'
    subst w
    exact h.unique _ (old i hi') _ _ rfl hj hi' hj'
  · intro i a hs
    exact no i a ⟨hs.1,hs.2.1,fun hu => hs.2.2 (sub _ hu)⟩

omit [Fintype V] [DecidableEq A] [DecidableEq I] in
theorem positive_tail (hd : ∀ i, 0 < d i) (h : Valid u v s t d f U)
    (a : A) (ha : 0 < f a) (hn : u a ≠ s) :
    ∃ b, v b = u a ∧ 0 < f b := by
  have bal : multiflowBalance s t d (u a) ≤ 0 := by
    apply Finset.sum_nonpos
    intro i _
    simp only [realEndpointBalance, if_neg hn]
    split <;> linarith [hd i]
  rw [← h.flow.2, div, sub_nonpos] at bal
  have hmem : a ∈ Finset.univ.filter (fun b => u b = u a) := by simp
  have hp := ha.trans_le ((Finset.single_le_sum (f := f) (fun e _ => h.flow.1 e) hmem).trans bal)
  by_contra! h0
  exact hp.not_ge (Finset.sum_nonpos fun b hb => h0 b (Finset.mem_filter.mp hb).2)

omit [Fintype V] [DecidableEq A] [DecidableEq I] in
theorem nonempty (hd : ∀ i, 0 < d i) (h : Valid u v s t d f U)
    (i : I) (hn : t i ≠ s) : ∃ a, 0 < f a := by
  have bal : multiflowBalance s t d (t i) < 0 := by
    apply Finset.sum_neg'
    · intro j _
      simp only [realEndpointBalance, if_neg hn]
      split <;> linarith [hd j]
    exact ⟨i,Finset.mem_univ _,by simp [realEndpointBalance,hn,hd]⟩
  rw [← h.flow.2, div, sub_neg] at bal
  by_contra! h0
  exact bal.not_ge ((Finset.sum_nonpos (fun a _ => h0 a)).trans
    (Finset.sum_nonneg fun a _ => h.flow.1 a))

omit [Fintype V] [DecidableEq I] in
theorem at_sink (hd : ∀ i, 0 < d i) (h : Valid u v s t d f U)
    (no : Stuck v t d f U) (a : A) (ha : 0 < f a)
    (hu : U (v a)) (hs : ∀ b, u b = v a → f b ≤ 0) :
    ∃ b, b ≠ a ∧ v b = v a ∧ 0 < f b := by
  by_contra! hn
  have bal : -f a = multiflowBalance s t d (v a) := by
    rw [← h.flow.2, div, Finset.sum_eq_zero, zero_sub, Finset.sum_eq_single a]
    · intro b hb hba
      exact le_antisymm (hn b hba (Finset.mem_filter.mp hb).2) (h.flow.1 b)
    · simp
    intro b hb
    exact le_antisymm (hs _ (Finset.mem_filter.mp hb).2) (h.flow.1 b)
  have ns : v a ≠ s := by
    intro he
    have hp : 0 ≤ multiflowBalance s t d (v a) := by
      apply Finset.sum_nonneg
      intro i _
      simp only [realEndpointBalance, if_pos he]
      split <;> linarith [hd i]
    linarith
  let T := Finset.univ.filter fun i => t i = v a
  have tot : ∑ i ∈ T, d i = f a := by
    simp only [multiflowBalance,realEndpointBalance,if_neg (Ne.symm ns),zero_sub,Finset.sum_neg_distrib,
      neg_inj,eq_comm (a := v a)] at bal
    unfold T
    rw [Finset.sum_filter]
    exact bal.symm
  have large (i) (hi : i ∈ T) : Excess v f (v a) (d i) := by
    refine ⟨a,rfl,lt_of_le_of_ne ((Finset.single_le_sum (fun j _ => (hd j).le) hi).trans_eq tot)
      (fun he => ?_)⟩
    exact no i a ⟨(Finset.mem_filter.mp hi).2.symm,he.le,fun _ => he.symm⟩
  have hne : T.Nonempty := by
    by_contra hx
    rw [Finset.not_nonempty_iff_eq_empty.mp hx,Finset.sum_empty] at tot
    exact ha.ne tot
  obtain ⟨i,hi⟩ := hne
  have eqi := (Finset.mem_filter.mp hi).2
  apply no i a
  have he : f a = d i := by
    rw [← tot, Finset.sum_eq_single_of_mem i hi]
    intro j hj hji
    exact (hji (h.unique _ hu _ _ (Finset.mem_filter.mp hj).2 eqi (large _ hj) (large _ hi))).elim
  exact ⟨eqi.symm,he.ge,fun _ => he⟩


omit [Fintype V] [DecidableEq I] in
theorem source_free (hr : ∀ e, ρ (u e) < ρ (v e)) (hd : ∀ i, 0 < d i)
    (h : Valid u v s t d f U) (no : Stuck v t d f U) (hne : ∃ a, 0 < f a) : ¬ U s := by
  intro hs
  have all (a : A) (ha : 0 < f a) : U (u a) := by
    induction hw : ρ (u a) using Nat.strong_induction_on generalizing a with
    | h n ih =>
      by_cases he : u a = s
      · exact he.symm ▸ hs
      obtain ⟨b,hb,hp⟩ := positive_tail hd h a ha he
      rw [← hb]
      exact h.down _ hp (ih _ (by rw [← hw,← hb]; exact hr b) b hp rfl)
  let E := Finset.univ.filter fun a => 0 < f a
  let N := E.image u
  let M := E.image v
  have mem (a) : a ∈ E ↔ 0 < f a := by simp [E]
  obtain ⟨e,he⟩ := hne
  obtain ⟨a,ha,hm⟩ := Finset.exists_max_image E (fun b => ρ (v b)) ⟨e,(mem _).mpr he⟩
  have hp := (mem _).mp ha
  have sink (b : A) (hb : u b = v a) : f b ≤ 0 := by
    by_contra! hpos
    exact (hm b ((mem _).mpr hpos)).not_gt (hb ▸ hr b)
  have hn : v a ∉ N := by
    intro hw
    obtain ⟨b,hb,heq⟩ := Finset.mem_image.mp hw
    exact (sink b heq).not_gt ((mem b).mp hb)
  have sub : insert (v a) N ⊆ insert s M := by
    intro w hw
    rcases Finset.mem_insert.mp hw with h1|h1
    · subst w
      exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem v ha)
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp h1
    by_cases hbs : u b = s
    · exact Finset.mem_insert.mpr (.inl hbs)
    obtain ⟨c,hc,hp'⟩ := positive_tail hd h b ((mem b).mp hb) hbs
    exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨c,(mem _).mpr hp',hc⟩)
  have cn : N.card = E.card := by
    apply Finset.card_image_iff.mpr
    intro b hb c hc hbc
    exact h.unary _ (all b ((mem _).mp hb)) b c rfl hbc.symm ((mem _).mp hb) ((mem _).mp hc)
  have cm : M.card = E.card := by
    have h1 := (Finset.card_le_card sub).trans (Finset.card_insert_le _ _)
    rw [Finset.card_insert_of_notMem hn, cn] at h1
    exact le_antisymm Finset.card_image_le (Nat.le_of_succ_le_succ h1)
  obtain ⟨b,hn,hb,hb'⟩ := at_sink hd h no a hp (h.down _ hp (all _ hp)) sink
  exact hn (Finset.card_image_iff.mp cm ((mem _).mpr hb') ha hb)


omit [Fintype V] [DecidableEq I] in
theorem continuation (hr : ∀ e, ρ (u e) < ρ (v e)) (hd : ∀ i, 0 < d i)
    (h : Valid u v s t d f (Marked u v f)) (no : Stuck v t d f (Marked u v f))
    (a : A) (w z : V) (k : ℤ) (ht : Turn u v f (Marked u v f) a w z k) :
    ∃ b r l, b ≠ a ∧ Turn u v f (Marked u v f) b z r l := by
  have ne : u a ≠ v a := fun e => (hr a).ne (congrArg ρ e)
  rcases ht with ⟨ha,⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,hm⟩⟩
  · by_cases ex : ∃ b, u b = v a ∧ 0 < f b
    · obtain ⟨b,hb,hp⟩ := ex
      exact ⟨b,v b,1,fun h => ne (h ▸ hb),hp,Or.inl ⟨hb.symm,rfl,rfl⟩⟩
    push Not at ex
    have hu := mark (u := u) (v := v) (f := f) (v a)
      (fun b _ hb _ hp _ => ((ex b hb).not_gt hp).elim)
      (fun b hb hp => ((ex b hb).not_gt hp).elim)
    obtain ⟨b,hne,hb,hp⟩ := at_sink hd h no a ha hu ex
    exact ⟨b,u b,-1,hne,hp,Or.inr ⟨hb.symm,rfl,rfl,hb.symm ▸ hu⟩⟩
  by_cases ex : ∃ b, b ≠ a ∧ u b = u a ∧ 0 < f b
  · obtain ⟨b,hne,hb,hp⟩ := ex
    exact ⟨b,v b,1,hne,hp,Or.inl ⟨hb.symm,rfl,rfl⟩⟩
  have only (b) (hb : u b = u a) (hp : 0 < f b) : b = a :=
    Classical.byContradiction fun hn => ex ⟨b,hn,hb,hp⟩
  have hu := mark (u := u) (v := v) (f := f) (u a)
    (fun b c hb hc hp hq => (only _ hb hp).trans (only _ hc hq).symm)
    (fun b hb hp => (only _ hb hp).symm ▸ hm)
  have hn : u a ≠ s := fun e => source_free hr hd h no ⟨a,ha⟩ (e ▸ hu)
  obtain ⟨b,hb,hp⟩ := positive_tail hd h a ha hn
  exact ⟨b,u b,-1,fun e => ne (by subst b; exact hb.symm),hp,
    Or.inr ⟨hb.symm,rfl,rfl,hb.symm ▸ hu⟩⟩


end Msverify.DGG

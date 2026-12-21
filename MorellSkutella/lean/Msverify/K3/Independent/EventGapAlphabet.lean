/- Fewer event sizes suffice for weights D,D,b when D=b+1. -/
import Msverify.K3.Independent.EventGap

namespace Msverify.K3.Game.Alphabet

open Forward Stable

variable {n D b : ℕ}

def small (D b : ℕ) (E : Finset (Fin n)) : Prop := E.card ≤ D ∨ E.card = D+b

abbrev w (D b : ℕ) : Fin 3 → ℕ := ![D,D,b]

variable {A B C E : Finset (Fin n)} {f g h : Pattern 3 n} {d : Fin 3 → ℕ}

theorem compose (hA : A ⊆ E) (hB : B ⊆ E)
    (hf : ∀ i, Exchange A (f i) (g i)) (hg : ∀ i, Exchange B (g i) (h i)) :
    ∀ i, Exchange E (f i) (h i) := by
  intro i
  rcases hf i with he|⟨ha,_⟩
  · rw [he]
    rcases hg i with he|⟨hb,hc⟩
    · exact Or.inl he
    exact Or.inr ⟨hB hb,hB hc⟩
  rcases hg i with he|⟨_,hc⟩
  · rw [← he]
    rcases hf i with he|⟨_,hc⟩
    · exact Or.inl he
    exact Or.inr ⟨hA ha,hA hc⟩
  exact Or.inr ⟨hA ha,hB hc⟩

theorem same (hA : A ⊆ E) (hf : ∀ i, Exchange A (f i) (g i)) :
    weight d E f = weight d E g := by
  unfold weight
  apply Finset.sum_congr rfl
  intro i _
  rcases hf i with he|⟨ha,hb⟩
  · rw [he]
  simp [hA ha,hA hb]

theorem other (dis : Disjoint A B) (hf : ∀ i, Exchange A (f i) (g i)) :
    weight d B f = weight d B g := by
  unfold weight
  apply Finset.sum_congr rfl
  intro i _
  rcases hf i with he|⟨ha,hb⟩
  · rw [he]
  simp [Finset.disjoint_left.mp dis ha,Finset.disjoint_left.mp dis hb]

theorem mono (hA : A ⊆ E) : weight d A f ≤ weight d E f := by
  unfold weight
  apply Finset.sum_le_sum
  intro i _
  by_cases ha : f i ∈ A
  · simp [ha,hA ha]
  simp [ha]
  split <;> simp

theorem combine (dis : Disjoint A B) : weight d (A ∪ B) f = weight d A f + weight d B f := by
  simp only [weight,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases ha : f i ∈ A
  · simp [ha,Finset.disjoint_left.mp dis ha]
  simp [ha]

theorem values (E : Finset (Fin n)) (f : Pattern 3 n) :
    let v := weight (w D b) E f
    v = 0 ∨ (v = b ∧ f 2 ∈ E) ∨ v = D ∨ v = (D:ℤ)+b ∨
      v = 2*(D:ℤ) ∨ v = 2*(D:ℤ)+b := by
  simp only [weight,Fin.sum_univ_three,w,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two]
  split_ifs <;> simp_all <;> omega

theorem upper (hd : D = b+1) (hA : A.card ≤ b)
    (fit : |weight (w D b) A f - (A.card : ℤ)| < (D : ℤ)) : weight (w D b) A f ≤ D := by
  have hv := (abs_lt.mp fit).2
  have h := values (D := D) (b := b) A f
  dsimp only at h
  rcases h with h|h|h|h|h|h <;> omega

theorem high (hd : D = b+1)
    (hA : A.card = D) (fit : |weight (w D b) A f - (A.card : ℤ)| < (D : ℤ)) :
    (weight (w D b) A f = b ∧ f 2 ∈ A) ∨ (D:ℤ) ≤ weight (w D b) A f := by
  have hv := (abs_lt.mp fit).1
  have h := values (D := D) (b := b) A f
  dsimp only at h
  rcases h with h|h|h|h|h|h
  · omega
  · exact Or.inl h
  all_goals right; omega

theorem test_middle (hb : 0 < b) (hd : D = b+1)
    (lo : D < E.card) (hi : E.card < D+b)
    (h1 : 0 < weight (w D b) E f) (h2 : weight (w D b) E f ≤ 2*(D:ℤ)) :
    |weight (w D b) E f - (E.card : ℤ)| < (D:ℤ) := by
  have h := values (D := D) (b := b) E f
  dsimp only at h
  rw [abs_lt]
  rcases h with h|h|h|h|h|h <;> omega

theorem test_large (hb : 0 < b) (hd : D = b+1)
    (lo : 2*D ≤ E.card) (hi : E.card < 2*D+b)
    (h1 : (D:ℤ)+b ≤ weight (w D b) E f) :
    |weight (w D b) E f - (E.card : ℤ)| < (D:ℤ) := by
  have h := values (D := D) (b := b) E f
  dsimp only at h
  rw [abs_lt]
  rcases h with h|h|h|h|h|h <;> omega

variable {L : List (Finset (Fin n))}

theorem middle (hb : 0 < b) (hd : D = b+1)
    (lo : D < E.card) (hi : E.card < D+b)
    (dis : Disjoint A B) (pieces : A ∪ B = E)
    (ca : A.card ≤ b) (cb : B.card ≤ b) (cc : C.card = D) (inc : C ⊆ E)
    (r : Run (w D b) D (C::B::A::L) f) : Run (w D b) D (E::L) f := by
  cases r with
  | @step _ _ g _ rg fg mg =>
    cases rg with
    | @step _ _ h _ rh fh mh =>
      cases rh with
      | @step _ _ j _ rj fj mj =>
        have ia : A ⊆ E := pieces ▸ Finset.subset_union_left
        have ib : B ⊆ E := pieces ▸ Finset.subset_union_right
        have two := compose ia ib mj mh
        refine Run.step rj (test_middle hb hd lo hi ?_ ?_) (compose (Finset.Subset.refl E) inc two mg)
        · rw [same (Finset.Subset.refl E) two]
          apply lt_of_lt_of_le _ (mono inc)
          have hpos := (abs_lt.mp fg).1
          omega
        have ha := upper hd ca fj
        have hb' := upper hd cb fh
        rw [← pieces,combine dis,other dis mj]
        omega

theorem large (hb : 0 < b) (hd : D = b+1)
    (lo : 2*D ≤ E.card) (hi : E.card < 2*D+b)
    (dis : Disjoint A B) (ia : A ⊆ E) (ib : B ⊆ E)
    (ca : A.card = D) (cb : B.card = D)
    (r : Run (w D b) D (B::A::L) f) : Run (w D b) D (E::L) f := by
  cases r with
  | @step _ _ g _ rg fg mg =>
    cases rg with
    | @step _ _ h _ rh fh mh =>
      refine Run.step rh (test_large hb hd lo hi ?_) (compose ia ib mh mg)
      apply le_trans _ (mono (Finset.union_subset ia ib))
      rw [combine dis, other dis mh]
      have h1 := high hd ca fh
      have h2 := high hd cb fg
      rcases h1 with ⟨e1,a⟩|h1 <;> rcases h2 with ⟨e2,c⟩|h2
      · rcases mh 2 with he|⟨_,h'⟩
        · exact False.elim (Finset.disjoint_left.mp dis (he ▸ a) c)
        exact False.elim (Finset.disjoint_left.mp dis h' c)
      all_goals omega

/-- Simulate every word by a word of events of size at most D or exactly D+b.
Only one direction of the simulation is needed, and the final triple is fixed. -/
theorem reduce (hb : 0 < b) (hd : D = b+1) (total : n = 2*D+b)
    (L : List (Finset (Fin n))) :
    ∃ W : List (Finset (Fin n)), (∀ E ∈ W, small D b E) ∧
      ∀ f, Run (w D b) D W f → Run (w D b) D L f := by
  induction L with
  | nil => exact ⟨[],by simp,fun _ h => h⟩
  | cons E L ih =>
    obtain ⟨W,law,keep⟩ := ih
    have transfer {f} (h : Run (w D b) D (E::W) f) : Run (w D b) D (E::L) f := by
      cases h with
      | step prior fit move => exact Run.step (keep _ prior) fit move
    by_cases ok : small D b E
    · refine ⟨E::W,?_,fun _ h => transfer h⟩
      simpa using And.intro ok law
    unfold small at ok
    have bound : E.card ≤ n := by simpa using Finset.card_le_univ E
    by_cases full : E.card = n
    · have he : E = Finset.univ := Finset.eq_univ_of_card E (by simpa using full)
      refine ⟨W,law,fun f h => Run.step (keep _ h) ?_ (fun _ => Or.inl rfl)⟩
      simp [he,weight,w,Fin.sum_univ_three,abs_lt]
      omega
    by_cases short : E.card < D+b
    · obtain ⟨A,ia,ca⟩ := Finset.exists_subset_card_eq (s := E) (show b ≤ E.card by omega)
      let B := E \ A
      have cb : B.card ≤ b := by
        rw [show B = E \ A from rfl,Finset.card_sdiff_of_subset ia]
        omega
      obtain ⟨C,ic,cc⟩ := Finset.exists_subset_card_eq (s := E) (show D ≤ E.card by omega)
      have split : A ∪ B = E := Finset.union_sdiff_of_subset ia
      have dis : Disjoint A B := Finset.disjoint_sdiff
      refine ⟨C::B::A::W,?_,fun _ h => transfer (middle hb hd (by omega) short dis
        split ca.le cb cc ic h)⟩
      simp only [List.forall_mem_cons]
      exact ⟨Or.inl cc.le,Or.inl (by omega),Or.inl (by omega),law⟩
    obtain ⟨A,ia,ca⟩ := Finset.exists_subset_card_eq (s := E) (show D ≤ E.card by omega)
    have rem : D ≤ (E \ A).card := by
      rw [Finset.card_sdiff_of_subset ia]
      omega
    obtain ⟨B,hb',cb⟩ := Finset.exists_subset_card_eq rem
    have ib : B ⊆ E := hb'.trans Finset.sdiff_subset
    have dis : Disjoint A B := Disjoint.mono_right hb' Finset.disjoint_sdiff
    refine ⟨B::A::W,?_,fun _ h => transfer (large hb hd (by omega) (by omega) dis ia ib ca cb h)⟩
    simp only [List.forall_mem_cons]
    exact ⟨Or.inl cb.le,Or.inl ca.le,law⟩

theorem wins {ι : Type} {S : ι → Pattern 3 n → Prop} {t : Fin n → Fin 3} {i : ι}
    (hb : 0 < b) (hd : D = b+1) (total : n = 2*D+b)
    (closed : ClosedOn (small D b) (w D b) D S) (goal : Goal (w D b) t (S i)) :
    Wins t (w D b) D := by
  intro L
  obtain ⟨W,law,keep⟩ := reduce hb hd total L
  have stable : ∀ E, small D b E → ∀ q : Equiv.Perm (Fin n), small D b (E.map q.toEmbedding) := by
    simp [small]
  obtain ⟨f,hf,r⟩ := reachableOn closed stable W law i (Equiv.refl _)
  obtain ⟨p,hp,ht⟩ := goal f hf
  exact ⟨f ∘ p,ht,reorder (keep _ r) p hp⟩

end Msverify.K3.Game.Alphabet

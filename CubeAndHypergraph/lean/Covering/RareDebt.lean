import Covering.RareForce

/-! Enough observable labels on the short or the long side. -/
open Finset Classical
noncomputable section
namespace Cube.Rare
open Focus
variable {I V W : Type} [DecidableEq I] [Fintype I] {q a b l : ℕ} [NeZero q]
    {P : Cell I q} {D : Finset I} {x : I → Fin q} {g : Bool}
    [AddCommGroup V] [DecidableEq V] [Binary V] {v : I → V}
    [AddCommGroup W] [DecidableEq W] [Binary W] {w : I → V × W}

def sound (v : I → V) (a b : ℕ) (g : Bool) (D : Finset I) (x : I → Fin q) (l : ℕ) :=
  (central a b g D x l).filter fun P => robust v D (live (plain a P))

def dependent (v : I → V) (a b : ℕ) (g : Bool) (D : Finset I) (x : I → Fin q) (l : ℕ) :=
  (central a b g D x l).filter fun P => ¬Indep v (live (plain a P))

omit [Binary V] [DecidableEq V] in
lemma charge (v : I → V) (ha : a < q) (ha' : 2 ≤ a) (hb : g = true → b=0)
    (D : Finset I) (x : I → Fin q) (l : ℕ) :
    (central a b g D x l).card ≤ (sound v a b g D x l).card +
      factor q D.card^2*(dependent v a (b+2) g D x l).card := by
  let S := dependent v a (b+2) g D x l
  have h : central a b g D x l ⊆ sound v a b g D x l ∪ (step D)^[2] S := by
    intro P hp
    by_cases he : robust v D (live (plain a P))
    · exact mem_union_left _ (mem_filter.mpr ⟨hp,he⟩)
    unfold robust at he
    push Not at he
    obtain ⟨J,hJ,hc,hn⟩ := he
    obtain ⟨Q,hQ,hs,he⟩ := force ha ha' hp hb hJ hc
    have hh : Q ∈ S := mem_filter.mpr ⟨hQ,by rwa [hs]⟩
    exact mem_union_right _ (near hh hJ hc he)
  exact (card_le_card h).trans ((card_union_le ..).trans (Nat.add_le_add_left (steps_bound ..) _))

lemma sound_card (v : I → V) (a b : ℕ) (g : Bool) (D : Finset I) (x : I → Fin q) (l : ℕ) :
    (sound v a b g D x l).card ≤ (testsOn v a b g (fun _ => True) D x l).card := by
  have hi : Set.InjOn (hist (q:=q) a v) ↑(sound v a b g D x l) := by
    intro P hp Q hq he
    obtain ⟨hp,hr⟩ := mem_filter.mp hp
    exact unique (central_row hp) (central_row (mem_filter.mp hq).1) hr he
  rw [← card_image_of_injOn hi]
  apply card_le_card
  apply image_mono
  intro P hp
  simpa [chosen] using (mem_filter.mp hp).1

omit [Binary V] [DecidableEq V] in
lemma base_indep (hp : P ∈ sound v a b g D x l) : Indep v (fixedSet a D x) := by
  obtain ⟨hp,hv⟩ := mem_filter.mp hp
  have h := hv ∅ (empty_subset _) (by simp)
  apply h.mono
  exact Subset.trans (by rw [live_eq a (central_row hp)]; exact subset_union_left)
    subset_union_left

lemma exception_card (hw : Indep w (fixedSet a D x ∪ D)) (b l : ℕ) (g : Bool) :
    (dependent (short w) a b g D x l).card ≤
      (testsOn w a b g exception D x l).card := by
  have hv : safe w D (fixedSet a D x) D.card :=
    fun J hJ _ => hw.mono (union_subset_union_right hJ)
  have hi : Set.InjOn (hist (q:=q) a w) ↑(dependent (short w) a b g D x l) := by
    intro P hp Q hq he
    have h := central_row (mem_filter.mp hp).1
    exact unique h (central_row (mem_filter.mp hq).1) (robust_of_safe h hv (.inr le_rfl)) he
  rw [← card_image_of_injOn hi]
  apply card_le_card
  apply image_mono
  intro P hp
  obtain ⟨hc,hd⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨hc,exception_of_bad
    (hw.mono (live_sub (row_plain a (central_row hc)))) hd⟩

theorem either_sample {M M' : ℝ} (ha : a < q) (ha' : 2 ≤ a) (hb : g = true → b=0)
    (hw : Indep w (fixedSet a D x ∪ D)) (hM : 0 < M)
    (hc : M+(factor q D.card:ℝ)^2*M' ≤ (central a b g D x l).card) :
    (Indep (short w) (fixedSet a D x) ∧
      M ≤ (testsOn (short w) a b g (fun _ => True) D x l).card) ∨
    M' ≤ (testsOn w a (b+2) g exception D x l).card := by
  by_cases h : M ≤ (sound (short w) a b g D x l).card
  · obtain ⟨P,hP⟩ := card_pos.mp (Nat.cast_pos.mp (hM.trans_le h))
    exact .inl ⟨base_indep hP,h.trans (Nat.cast_le.mpr (sound_card ..))⟩
  right
  have he := (Nat.cast_le (α:=ℝ)).mpr (charge (short w) ha ha' hb D x l)
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_pow] at he
  apply le_trans _ (Nat.cast_le.mpr (exception_card hw (b+2) l g))
  have pf : (0:ℝ) < factor q D.card := by unfold factor; positivity
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos pf)
  linarith only [hc,he,h]

end Cube.Rare

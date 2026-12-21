import Covering.PartiteProduct

/-! The density-one endpoint is determined by the largest partite
subgraph, including the distinction at equality. -/
open Finset Classical
noncomputable section
namespace Covers.Partite
open Lower Transfer Law

variable {V W E : Type} [Fintype W] [DecidableEq W] [Fintype E]
    {r t : ℕ} {G : E → Finset W} {A B : Finset (Finset W)}

omit [DecidableEq W] in
lemma partite_full (h : ∀ a ∈ A, a.card = r) (ha : A.Nonempty)
    (f : W → Fin r) (hf : ∀ a ∈ A, (a.val.map f).Nodup) :
    density A r 1 = 1 := by
  have hr (a) (he : a ∈ A) : a.val.map f = univ.val :=
    full (hf a he) (by rw [Multiset.card_map,Fintype.card_fin]; exact h _ he)
  let T : Finset (Finset (Fin r)) := {univ}
  have ht : ∀ b ∈ T, b.card = r := by simp [T]
  have hu : 1 ≤ T.card := by simp [T]
  have one : 1 ≤ density T r 1 := by
    have hit := opt_hit T r 1 ht hu r (Function.Embedding.refl _)
    obtain ⟨a,ha⟩ := card_pos.mp hit
    have c : 1 ≤ (opt T r 1 r).card := card_pos.mpr ⟨_,(mem_filter.mp ha).2⟩
    apply le_trans _ (ratio_le T r 1 r)
    simpa [ratio] using c
  apply le_antisymm (density_one ..) (one.trans (Transfer.compare h (card_pos.mpr ha) ht hu ?_))
  intro P hp
  have hinto : into A T f := fun a he => ⟨univ,by simp [T],hr a he⟩
  obtain ⟨a,ha'⟩ := card_pos.mp (hp f hinto)
  obtain ⟨he,hp'⟩ := mem_filter.mp ha'
  rw [hr a he] at hp'
  exact card_pos.mpr ⟨univ,mem_filter.mpr ⟨by simp [T],hp'⟩⟩


omit [Fintype W] in
lemma discard (h : ∀ a ∈ A, a.card = r) (ht : t ≤ A.card) (hb : B ⊆ A)
    (he : A.card < t+B.card) : density B r 1 ≤ density A r t := by
  apply ciSup_le
  intro n
  apply le_trans _ (ratio_le A r t n)
  unfold ratio
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply min_opt B r 1 _ (opt_sub A r t n)
  intro g
  let D := A.filter (fun a => a.val.map g ∈ opt A r t n)
  have hd : t ≤ D.card := opt_hit A r t h ht n g
  have hp : ¬Disjoint D B := by
    intro hf
    have hu := card_le_card (union_subset (show D ⊆ A from filter_subset ..) hb)
    rw [card_union_of_disjoint hf] at hu
    omega
  obtain ⟨a,ha,ha'⟩ := not_disjoint_iff.mp hp
  exact card_pos.mpr ⟨a,mem_filter.mpr ⟨ha',(mem_filter.mp ha).2⟩⟩

lemma above (hr : 0 < r) (hi : Function.Injective G) (hG : ∀ i, (G i).card = r)
    (ht : t ≤ Fintype.card E) (he : Fintype.card E < t+best G r) :
    density (univ.image G) r t = 1 := by
  obtain ⟨f,hf⟩ := attain G hr
  let A := univ.image G
  let B := A.filter (fun a => (a.val.map f).Nodup)
  have hc : B.card = best G r := by
    rw [← hf]
    unfold B A
    rw [filter_image,card_image_of_injective _ hi]
    rfl
  have hn : A.card = Fintype.card E := by
    unfold A
    rw [card_image_of_injective _ hi,card_univ]
  have h (a) (ha : a ∈ A) : a.card = r := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    exact hG i
  have hb : B ⊆ A := filter_subset ..
  have hs : density B r 1 = 1 := partite_full (fun a ha => h a (hb ha))
    (card_pos.mp (by omega)) f (fun _ ha => (mem_filter.mp ha).2)
  exact le_antisymm (density_one ..) (hs.ge.trans (discard (A:=A) h (by omega) hb (by omega)))

end Covers.Partite

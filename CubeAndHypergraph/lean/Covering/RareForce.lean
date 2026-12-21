import Covering.Nearby

/-! Turn a failure of the short recovery criterion into an observable
dependence at distance at most two. The changed positions have
different active symbols when distinctness is required. -/
noncomputable section
open Finset Classical
namespace Cube.Rare
variable {I : Type} [DecidableEq I] [Fintype I] {q a b l : ℕ} [NeZero q]
    {P Q : Cell I q} {D J : Finset I} {x : I → Fin q} {g : Bool}

omit [DecidableEq I] in
lemma on_iff (ha : a < q) {i : I} (hi : i ∉ stars P) :
    i ∈ live (plain a P) ↔ q-a ≤ (read P i).val := by
  rw [active,plain,← some_read hi,Option.map_some,ne_eq,Option.some.injEq,erase]
  split
  next h => simp [not_le.mpr h]
  next h =>
    have he : read P i ≠ 0 := fun h0 => h (by rw [h0,Fin.val_zero]; omega)
    simp [he,le_of_not_gt h]

def upper (ha : a < q) : Fin a ↪ Fin q :=
  ⟨fun i => ⟨q-a+i.val,by omega⟩,fun _ _ h => Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))⟩

lemma idle_at (ha : a < q) (hp : P ∈ central a b g D x l)
    (hb : g = true → b=0) (hg : g = true) {i} (hi : i ∈ D \ stars P) :
    (read P i).val < q-a := by
  obtain ⟨hD,hs⟩ := mem_sdiff.mp hi
  have hc := (mem_filter.mp hp).2
  rw [hb hg,level,Nat.le_zero] at hc
  by_contra! hn
  have ht := (on_iff ha hs).mpr hn
  have h1 : i ∈ D ∩ bottom (plain a P) :=
    mem_inter.mpr ⟨hD,mem_sdiff.mpr ⟨ht,by rwa [stars_plain]⟩⟩
  exact (card_pos.mpr ⟨i,h1⟩).ne' hc

lemma stays_good (ha : a < q) (hp : P ∈ central a b g D x l) (hb : g = true → b=0)
    (eq : stars Q = stars P) (f : ↥J ↪ Fin a)
    (hin : ∀ i (hi : i ∈ J), read Q i = upper ha (f ⟨i,hi⟩))
    (hout : ∀ i, i ∉ J → Q i = P i) : Idle.Good g D Q := by
  unfold Idle.Good
  rw [eq]
  intro hg i hi j hj h
  have h0 (u : I) (hu : u ∉ J) : read Q u = read P u := by simp [read,hout u hu]
  have h1 (u : I) (hu : u ∈ J) : q-a ≤ (read Q u).val := by
    rw [hin u hu]
    exact Nat.le_add_right _ _
  by_cases hI : i ∈ J
  · by_cases hJ : j ∈ J
    · rw [hin i hI,hin j hJ] at h
      exact congrArg Subtype.val (f.injective ((upper ha).injective h))
    have hh := h1 i hI
    rw [h,h0 j hJ] at hh
    exact (not_lt.mpr hh (idle_at ha hp hb hg hj)).elim
  by_cases hJ : j ∈ J
  · have hh := h1 j hJ
    rw [← h,h0 i hI] at hh
    exact (not_lt.mpr hh (idle_at ha hp hb hg hi)).elim
  rw [h0 i hI,h0 j hJ] at h
  exact (mem_filter.mp (mem_filter.mp hp).1).2 hg hi hj h

theorem force (ha : a < q) (ha' : 2 ≤ a) (hp : P ∈ central a b g D x l)
    (hb : g = true → b=0) (hj : J ⊆ D) (hc : J.card ≤ 2) :
    ∃ Q ∈ central a (b+2) g D x l, live (plain a Q) = live (plain a P) ∪ J ∧
      ∀ i, i ∉ J → P i = Q i := by
  let U := J \ live (plain a P)
  have hU : U.card ≤ 2 := (card_le_card sdiff_subset).trans hc
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α:=↥U) (β:=Fin a)
    (by simpa using hU.trans ha')
  let Q : Cell I q := fun i => if hi : i ∈ U then some (upper ha (f ⟨i,hi⟩)) else P i
  have hs (i) (hi : i ∈ U) : i ∉ stars P :=
    fun h => (mem_sdiff.mp hi).2 (star_live _ (by rwa [stars_plain]))
  have h1 (i) (hi : i ∈ U) : read Q i = upper ha (f ⟨i,hi⟩) := by simp [read,Q,hi]
  have h2 (i) (hi : i ∉ U) : Q i = P i := dif_neg hi
  have eq : stars Q = stars P := by
    ext i
    by_cases hi : i ∈ U
    · simp [hs i hi,show Q i ≠ none by simp [Q,hi]]
    simp [h2 i hi]
  have h3 : live (plain a Q) = live (plain a P) ∪ J := by
    ext i
    by_cases hi : i ∈ U
    · have ht : i ∉ stars Q := by rw [eq]; exact hs _ hi
      rw [on_iff ha ht,h1 i hi]
      exact iff_of_true (Nat.le_add_right _ _) (mem_union_right _ (mem_sdiff.mp hi).1)
    have he : i ∈ J → i ∈ live (plain a P) := fun h => by
      by_contra hn
      exact hi (mem_sdiff.mpr ⟨h,hn⟩)
    rw [mem_union,or_iff_left_of_imp he]
    simp [plain,h2 i hi]
  have hrow : Q ∈ row D x l := by
    have hr := mem_row.mp (central_row hp)
    refine mem_row.mpr ⟨by rw [eq,hr.1],fun i hi => ?_⟩
    exact (h2 _ (fun h => hi (hj (mem_sdiff.mp h).1))).trans (hr.2 _ hi)
  refine ⟨Q,mem_filter.mpr ⟨mem_filter.mpr
    ⟨hrow,stays_good ha hp hb eq f h1 h2⟩,?_⟩,h3,fun i hi =>
      (h2 i (fun h => hi (mem_sdiff.mp h).1)).symm⟩
  have h4 := live_card a hrow
  rw [h3,inter_union_distrib_left] at h4
  have h5 := card_union_le (D ∩ live (plain a P)) (D ∩ J)
  rw [live_card a (central_row hp)] at h5
  have h6 := (card_le_card (inter_subset_right : D ∩ J ⊆ J)).trans hc
  have h7 := (mem_filter.mp hp).2
  omega

end Cube.Rare

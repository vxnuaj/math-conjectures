import Covering.Labels

/-! Restrictions to free coordinates preserve every moving star.
A continuation keeps the anchor's fixed nonzero letters, and permits
all other free positions to be reassigned. -/
open Finset
noncomputable section
namespace Cube

variable {I : Type} [DecidableEq I] [Fintype I] {q l k h : ℕ} [NeZero q]
    {P Q A : Cell I q} {D : Finset I} {x : I → Fin q}

def dirs (D : Finset I) (A : Cell I q) := D \ bottom A
def level (D : Finset I) (A : Cell I q) := (D ∩ bottom A).card
def part (D : Finset I) (x : I → Fin q) (l h : ℕ) :=
  (row D x l).filter (fun A => level D A = h)

def cont (D : Finset I) (A : Cell I q) (l : ℕ) := row (dirs D A) (read A) l
def base (D : Finset I) (x : I → Fin q) := Dᶜ.filter (fun i => x i ≠ 0)

@[simp] lemma mem_part : P ∈ part D x l h ↔ P ∈ row D x l ∧ level D P = h := mem_filter

lemma dirs_card (D : Finset I) (A : Cell I q) :
    (dirs D A).card = D.card - level D A := by
  have he := card_sdiff_add_card_inter D (bottom A)
  unfold dirs level; omega

lemma base_eq (ha : A ∈ row D x l) : bottom A \ D = base D x := by
  ext i
  by_cases hi : i ∈ D <;> simp [base,hi,(mem_row.mp ha).2]

lemma level_eq (ha : A ∈ row D x l) :
    (base D x).card + level D A = (bottom A).card := by
  rw [← base_eq ha,level,inter_comm,card_sdiff_add_card_inter]

lemma base_bounds (ha : A ∈ row D x l) :
    (base D x).card ≤ (bottom A).card ∧ (live A).card ≤ (base D x).card + D.card := by
  have he : live A ⊆ base D x ∪ D := by
    rw [← base_eq ha]
    intro i hi
    by_cases hd : i ∈ D
    · exact mem_union_right _ hd
    exact mem_union_left _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hi,fun h => hd (stars_sub ha h)⟩,hd⟩)
  exact ⟨by rw [← level_eq ha]; omega,(card_le_card he).trans (card_union_le ..)⟩

lemma cont_agree (hp : P ∈ cont D A l) (i : I) (hi : i ∈ bottom A) : P i = A i := by
  have hn : i ∉ dirs D A := by simp [dirs,hi]
  rw [(mem_row.mp hp).2 _ hn,some_read (mem_sdiff.mp hi).2]

lemma cont_sub (ha : A ∈ row D x l) : cont D A l ⊆ row D x l := by
  intro P hp
  refine mem_row.mpr ⟨(mem_row.mp hp).1,fun i hi => ?_⟩
  rw [(mem_row.mp hp).2 i (mt (fun h => (mem_sdiff.mp h).1) hi)]
  simp [read,(mem_row.mp ha).2 i hi]

lemma cont_iff (ha : A ∈ row D x l) (hp : P ∈ row D x l) :
    P ∈ cont D A l ↔ ∀ i ∈ D ∩ bottom A, P i = A i := by
  constructor
  · exact fun h i hi => cont_agree h i (mem_inter.mp hi).2
  intro h
  refine mem_row.mpr ⟨(mem_row.mp hp).1,fun i hi => ?_⟩
  by_cases hd : i ∈ D
  · have hb : i ∈ bottom A := by by_contra hn; exact hi (mem_sdiff.mpr ⟨hd,hn⟩)
    rw [h i (mem_inter.mpr ⟨hd,hb⟩),some_read (mem_sdiff.mp hb).2]
  simp [read,(mem_row.mp ha).2 i hd,(mem_row.mp hp).2 i hd]

lemma cont_bot (hp : P ∈ cont D A l) : bottom A ⊆ bottom P := by
  intro i hi
  rw [fixed,cont_agree hp i hi]; exact fixed.mp hi

omit [DecidableEq I] [Fintype I] in
lemma enumerate (hc : D.card = k) :
    ∃ e : Fin k ↪ I, ∀ i, i ∈ D ↔ ∃ j, e j = i := by
  let f := equivFinOfCardEq hc
  refine ⟨f.symm.toEmbedding.trans (Function.Embedding.subtype _),fun i => ?_⟩
  constructor
  · intro hi
    exact ⟨f ⟨i,hi⟩,congrArg Subtype.val (f.symm_apply_apply ⟨i,hi⟩)⟩
  rintro ⟨j,rfl⟩
  exact (f.symm j).property

def cut (e : Fin k ↪ I) (P : Cell I q) : Cell (Fin k) q := fun i => P (e i)

variable {e : Fin k ↪ I}
omit [NeZero q] in
lemma cut_stars (he : ∀ i, i ∈ D ↔ ∃ j, e j = i) (hp : P ∈ row D x l) :
    (stars (cut e P)).map e = stars P := by
  ext i
  constructor
  · intro hi
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
    simpa only [star,cut] using hj
  intro hi
  obtain ⟨j,rfl⟩ := (he i).mp (stars_sub hp hi)
  exact mem_map.mpr ⟨j,by simpa only [star,cut] using hi,rfl⟩

omit [NeZero q] in
lemma cut_inj (he : ∀ i, i ∈ D ↔ ∃ j, e j = i) (x : I → Fin q) (l : ℕ) :
    Set.InjOn (cut (q := q) e) ↑(row D x l) := by
  intro P hp Q hq eq
  funext i
  by_cases hi : i ∈ D
  · obtain ⟨j,rfl⟩ := (he i).mp hi
    exact congrFun eq j
  rw [(mem_row.mp hp).2 i hi,(mem_row.mp hq).2 i hi]

theorem cut_image (hc : D.card = k) (he : ∀ i, i ∈ D ↔ ∃ j, e j = i)
    (x : I → Fin q) (l : ℕ) : (row D x l).image (cut e) = layer (Fin k) q l := by
  apply eq_of_subset_of_card_le
  · intro f hf
    obtain ⟨P,hp,rfl⟩ := mem_image.mp hf
    exact mem_layer.mpr (by rw [← card_map (f := e),cut_stars he hp,(mem_row.mp hp).1])
  rw [card_image_of_injOn (cut_inj he ..),row_card,hc,layer_card,Fintype.card_fin]

lemma cut_bottom (he : ∀ i, i ∈ D ↔ ∃ j, e j = i) (P : Cell I q) :
    (bottom (cut e P)).map e = D ∩ bottom P := by
  ext i
  constructor
  · intro hi
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
    exact mem_inter.mpr ⟨(he _).mpr ⟨j,rfl⟩,by simpa only [fixed,cut] using hj⟩
  intro hi
  obtain ⟨j,rfl⟩ := (he i).mp (mem_inter.mp hi).1
  exact mem_map.mpr ⟨j,by simpa only [fixed,cut] using (mem_inter.mp hi).2,rfl⟩

lemma cont_level (he : ∀ i, i ∈ dirs D A ↔ ∃ j, e j = i) (hp : P ∈ cont D A l) :
    level D P = level D A + (bottom (cut e P)).card := by
  rw [← card_map (f := e),cut_bottom he]
  have hs : D ∩ bottom P = (D ∩ bottom A) ∪ (dirs D A ∩ bottom P) := by
    ext i; simp only [dirs,mem_inter,mem_union,mem_sdiff]
    have : i ∈ bottom A → i ∈ bottom P := fun h => cont_bot hp h
    tauto
  unfold level
  rw [hs,dirs,card_union_of_disjoint (disjoint_left.mpr fun _ hi hj =>
    (mem_sdiff.mp (mem_inter.mp hj).1).2 (mem_inter.mp hi).2)]

lemma cont_live (he : ∀ i, i ∈ dirs D A ↔ ∃ j, e j = i)
    (ha : A ∈ row D x l) (hp : P ∈ cont D A l) :
    live P = bottom A ∪ (live (cut e P)).map e := by
  ext i
  constructor
  · intro hi
    by_cases hb : i ∈ bottom A
    · exact mem_union_left _ hb
    have hd : i ∈ D := by
      by_contra hn
      have heq := (mem_row.mp (cont_sub ha hp)).2 i hn
      apply hb; rw [fixed,(mem_row.mp ha).2 i hn,← heq]
      exact ⟨active.mp hi,by rw [heq]; simp⟩
    obtain ⟨j,rfl⟩ := (he i).mp (mem_sdiff.mpr ⟨hd,hb⟩)
    exact mem_union_right _ (mem_map.mpr ⟨j,by simpa only [active,cut] using hi,rfl⟩)
  intro hi
  rcases mem_union.mp hi with hi|hi
  · exact (mem_sdiff.mp (cont_bot hp hi)).1
  obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
  simpa only [active,cut] using hj

end Cube

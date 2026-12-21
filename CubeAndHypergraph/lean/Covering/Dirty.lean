import Covering.Levels

/-! An unused vector in the span can be charged to a dependent extension.
One dependent extension pays for at most one predecessor per nonstar. -/
open Finset
noncomputable section
namespace Cube
open Classical

variable {I : Type} [Fintype I] [DecidableEq I] {q l t : ℕ} [NeZero q]
    {P : Cell I q} {D : Finset I} {x : I → Fin q}
    {V : Type} [AddCommGroup V] [DecidableEq V] [Binary V] {v : I → V}

def bad (v : I → V) (D : Finset I) (x : I → Fin q) (l : ℕ) :=
  (row D x l).filter (fun P => ¬Indep v (live P))

def dirty (v : I → V) (D : Finset I) (x : I → Fin q) (l : ℕ) :=
  (row D x l).filter (fun P => ¬Clean v D P)

def prev (D : Finset I) (P : Cell I q) :=
  insert P ((D \ stars P).image (fun i => Function.update P i (some 0)))

lemma prev_card (hp : P ∈ row D x l) : (prev D P).card ≤ (D.card-l)+1 := by
  apply (card_insert_le ..).trans
  rw [← (mem_row.mp hp).1,← card_sdiff_of_subset (stars_sub hp)]
  exact Nat.add_le_add_right card_image_le _

lemma dirty_prev (hq : 2 ≤ q) (hp : P ∈ dirty v D x l) :
    ∃ Q ∈ bad v D x l, P ∈ prev D Q := by
  obtain ⟨hp,hn⟩ := mem_filter.mp hp
  by_cases hi : Indep v (live P)
  · have ho := mt (fun h => And.intro hi h) hn
    push Not at ho
    obtain ⟨i,hd,hi',hv⟩ := ho
    have hz : P i = some 0 := by simpa using hi'
    let a : Fin q := ⟨1,hq⟩
    have ha : a ≠ 0 := fun he => by have e := congrArg Fin.val he; simp [a] at e
    let Q := Function.update P i (some a)
    have hs : stars Q = stars P := by
      ext j
      by_cases hj : j = i
      · subst j; simp [Q,hz]
      simp [Q,hj]
    have hl : live Q = insert i (live P) := by
      ext j
      by_cases hj : j = i
      · subst j; simp [Q,ha]
      simp [Q,hj]
    have hb : Q ∈ bad v D x l := by
      refine mem_filter.mpr ⟨mem_row.mpr ⟨by rw [hs,(mem_row.mp hp).1],fun j hj => ?_⟩,?_⟩
      · have ne : j ≠ i := fun e => hj (e ▸ hd)
        simp [Q,ne,(mem_row.mp hp).2 _ hj]
      rw [hl]
      exact fun he => he.outside (mem_insert_self ..) (subset_insert ..) hi' hv
    refine ⟨Q,hb,mem_insert_of_mem (mem_image.mpr ⟨i,
      mem_sdiff.mpr ⟨hd,by simp [hs,hz]⟩,?_⟩)⟩
    funext j
    by_cases hj : j = i
    · subst j; simp [hz]
    simp [Q,hj]
  exact ⟨P,mem_filter.mpr ⟨hp,hi⟩,mem_insert_self ..⟩

theorem dirty_card (hq : 2 ≤ q) :
    (dirty v D x l).card ≤ (bad v D x l).card * (D.card-l+1) := by
  have he : dirty v D x l ⊆ (bad v D x l).biUnion (prev D) :=
    fun _ hp => mem_biUnion.mpr (dirty_prev hq hp)
  exact ((card_le_card he).trans card_biUnion_le).trans
    ((sum_le_sum (g := fun _ => D.card-l+1) fun _ hb => prev_card (mem_filter.mp hb).1).trans
      (sum_const_nat (by intros; rfl)).le)

lemma live_sub (hp : P ∈ row D x l) : live P ⊆ base D x ∪ D := by
  intro i hi
  by_cases hd : i ∈ D
  · exact mem_union_right _ hd
  rw [← base_eq hp]
  exact mem_union_left _ (mem_sdiff.mpr
    ⟨mem_sdiff.mpr ⟨hi,fun h => hd (stars_sub hp h)⟩,hd⟩)

lemma level_le (hp : P ∈ row D x l) : level D P ≤ D.card-l := by
  have hh := (base_bounds hp).2
  have he := level_eq hp
  have hc := bottom_card P
  rw [(mem_row.mp hp).1] at hc
  omega

lemma full_live (hp : P ∈ part D x l (D.card-l)) : live P = base D x ∪ D := by
  obtain ⟨hp,he⟩ := mem_part.mp hp
  apply eq_of_subset_of_card_le (live_sub hp)
  apply (card_union_le ..).trans
  have h := level_eq hp
  have hc := bottom_card P
  rw [(mem_row.mp hp).1] at hc
  omega

omit [NeZero q] in
lemma size_eq {d j : ℕ} (hl : l ≤ d) (hj : j ≤ d-l) :
    size q d l j = d.choose l * (d-l).choose j * (q-1)^j := by
  have hc : d.choose (d-l) * (d-l).choose j = d.choose j * (d-j).choose (d-l-j) :=
    Nat.choose_mul hj
  rw [Nat.choose_symm hl,Nat.sub_right_comm, Nat.choose_symm (by omega : l ≤ d-j)] at hc
  rw [size,hc]

theorem no_dirty (hq : 2 ≤ q) (hl : l ≤ D.card)
    (hf : (bad v D x l).card < D.card.choose l) : dirty v D x l = ∅ := by
  have hi : Indep v (base D x ∪ D) := by
    by_contra hn
    have hs : part D x l (D.card-l) ⊆ bad v D x l := fun _ hp =>
      mem_filter.mpr ⟨(mem_part.mp hp).1,by rwa [full_live hp]⟩
    have hh := (card_le_card hs).trans_lt hf
    rw [part_card,size_eq hl le_rfl,Nat.choose_self,mul_one] at hh
    exact (not_lt_of_ge (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega)))) hh
  apply eq_empty_iff_forall_notMem.mpr
  intro P hp
  obtain ⟨hp,hn⟩ := mem_filter.mp hp
  exact hn ⟨hi.mono (live_sub hp),fun _ hd h => hi.outside
    (mem_union_right _ hd) (live_sub hp) h⟩

end Cube

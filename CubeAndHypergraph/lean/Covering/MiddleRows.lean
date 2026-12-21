import Covering.Short

/-! A central interval of levels. Dirty subfaces there charge to
dependent subfaces in the interval enlarged by one on the right. -/
open Finset Classical
noncomputable section
namespace Cube.Focus

variable {I : Type} [Fintype I] [DecidableEq I] {q l b c k L : ℕ} [NeZero q]
    {V W : Type} [AddCommGroup V] [DecidableEq V] [Binary V]
    [AddCommGroup W] [DecidableEq W] [Binary W]
    {v : I → V} {w : I → V × W}
    {D : Finset I} {x : I → Fin q} {P A : Cell I q}

def middle (q d l b c : ℕ) := tail q d l b - tail q d l (c+1)

def strip (D : Finset I) (x : I → Fin q) (l b c : ℕ) :=
  (row D x l).filter fun P => b ≤ level D P ∧ level D P ≤ c

def exceptions (v : I → V) (D : Finset I) (x : I → Fin q) (l b c : ℕ) :=
  (strip D x l b (c+1)).filter fun A => ¬Indep v (live A)

def normal (k L b c : ℕ) (j : ℕ) (_ : Label V q) :=
  k+b < j+L ∧ j ≤ k+c

def special (k c : ℕ) (j : ℕ) (y : Label (V × W) q) :=
  j ≤ k+c+1 ∧ exception y

lemma middle_card (D : Finset I) (x : I → Fin q) (l : ℕ) (bc : b ≤ c) :
    (strip D x l b c).card = middle q D.card l b c := by
  let T (r) := (row D x l).filter fun A => r ≤ level D A
  have s : T (c+1) ⊆ T b := fun _ h =>
    mem_filter.mpr ⟨(mem_filter.mp h).1,by have := (mem_filter.mp h).2; omega⟩
  have e : strip D x l b c = T b \ T (c+1) := by
    ext
    simp only [T,strip,mem_sdiff,mem_filter]
    grind
  rw [e,card_sdiff_of_subset s]
  unfold middle T
  rw [tail_card,tail_card]

lemma prev_level (hp : P ∈ prev D A) :
    level D P ≤ level D A ∧ level D A ≤ level D P + 1 := by
  rcases mem_insert.mp hp with rfl | hi
  · omega
  obtain ⟨i,_,rfl⟩ := mem_image.mp hi
  let S := D ∩ bottom (Function.update A i (some (0:Fin q)))
  have a : S ⊆ D ∩ bottom A := by
    intro j hj
    by_cases he : j = i
    · simp [S,he] at hj
    simpa [S,he] using hj
  have b : D ∩ bottom A ⊆ insert i S := by
    intro j hj
    by_cases he : j = i
    · exact mem_insert.mpr (Or.inl he)
    exact mem_insert.mpr (Or.inr (by simpa [S,he] using hj))
  exact ⟨card_le_card a,(card_le_card b).trans (card_insert_le ..)⟩

lemma count_normal (hq : 2 ≤ q) (bc : b ≤ c)
    (lo : (base D x).card ≤ k) (hi : k < (base D x).card + L) (l : ℕ) (v : I → V) :
    middle q D.card l b c ≤ mass v D x (normal k L b c) l b +
      (exceptions v D x l b c).card * (D.card-l+1) := by
  let S := (row D x l).filter (valid v D (normal k L b c) b)
  let F := exceptions v D x l b c
  have sub : strip D x l b c ⊆ S ∪ F.biUnion (prev D) := by
    intro P hp
    obtain ⟨hP,h₁,h₂⟩ := mem_filter.mp hp
    by_cases cl : Clean v D P
    · have he := level_eq hP
      exact mem_union_left _ (mem_filter.mpr ⟨hP,h₁,cl,by unfold eligible normal; omega⟩)
    obtain ⟨A,hA,pa⟩ := dirty_prev hq (mem_filter.mpr ⟨hP,cl⟩)
    have he := prev_level pa
    exact mem_union_right _ (mem_biUnion.mpr ⟨A,mem_filter.mpr
      ⟨mem_filter.mpr ⟨(mem_filter.mp hA).1,by omega⟩,(mem_filter.mp hA).2⟩,pa⟩)
  rw [← middle_card D x l bc]
  apply (card_le_card sub).trans
  apply (card_union_le ..).trans
  apply Nat.add_le_add_left
  exact card_biUnion_le.trans ((sum_le_sum (g := fun _ => D.card-l+1)
    fun _ h => prev_card (mem_filter.mp (mem_filter.mp h).1).1).trans
    (sum_const_nat (by intros; rfl)).le)

omit [Binary V] [Binary W] in
lemma count_special (w : I → V × W) (lo : (base D x).card ≤ k) (l b c : ℕ) :
    (exceptions (short w) D x l b c).card ≤
      mass w D x (special k c) l b + (dirty w D x l).card := by
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro P hp
  obtain ⟨hp,hbad⟩ := mem_filter.mp hp
  obtain ⟨hP,h₁,h₂⟩ := mem_filter.mp hp
  by_cases cl : Clean w D P
  · have he := level_eq hP
    exact mem_union_left _ (mem_filter.mpr
      ⟨hP,h₁,cl,by unfold eligible special; exact ⟨by omega,exception_of_bad cl.1 hbad⟩⟩)
  exact mem_union_right _ (mem_filter.mpr ⟨hP,cl⟩)

theorem comparison (w : I → V × W) (hq : 2 ≤ q) (bc : b ≤ c)
    (lo : (base D x).card ≤ k) (hi : k < (base D x).card + L) (l : ℕ) :
    middle q D.card l b c ≤ mass (short w) D x (normal k L b c) l b +
      (mass w D x (special k c) l b + (bad w D x l).card * (D.card-l+1)) * (D.card-l+1) :=
  (count_normal hq bc lo hi l (short w)).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ ((count_special w lo l b c).trans
      (Nat.add_le_add_left (dirty_card hq) _))) _)
end Cube.Focus

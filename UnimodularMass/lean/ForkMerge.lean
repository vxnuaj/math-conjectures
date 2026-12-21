import ForkMasks
/-! Factorization by the carry and the two child states. -/
noncomputable section
open Finset Real
namespace Mass.Hierarchy
variable {I : Type} [DecidableEq I] {U V A X Y : Finset I} {F G : Finset (Fork I)}
  {z : I → ℝ} {b : ℤ}

def into (c : ℤ) (p : ℤ × ℤ) := p.1 + p.2 - c

def choices (c : ℤ) := (two ×ˢ two).filter fun p => into c p ∈ two

def halves (z : I → ℝ) (U V X : Finset I) := (state z X U,state z X V)

def below (c b : ℤ) := (choices c).filter fun p => into c p = b

theorem mem_choices {c : ℤ} {p : ℤ × ℤ} :
    p ∈ choices c ↔ (p.1 ∈ two ∧ p.2 ∈ two) ∧ into c p ∈ two := by
  simp only [choices,mem_filter,mem_product]

theorem divides (d : Disjoint U V) (z : I → ℝ) (X : Finset I) :
    into (carry z U V) (halves z U V X) = state z X (U ∪ V) := (state_union d z X).symm

theorem splits (d : Disjoint U V) (h : X ∈ paths z (U ∪ V) (join U V F G) b) :
    halves z U V X ∈ below (carry z U V) b := by
  obtain ⟨_,e,t⟩ := mem_paths.mp h
  have a := t _ (root _ _)
  rw [branchNodes] at t
  rw [below,mem_filter,mem_choices,divides d,e]
  exact ⟨⟨⟨t _ (mem_insert_of_mem (mem_union_left _ (root _ _))),
    t _ (mem_insert_of_mem (mem_union_right _ (root _ _)))⟩,e ▸ a⟩,rfl⟩

theorem restricts (s : Tree U F) (e : state z X U = b)
    (m : ∀ A ∈ nodes U F, state z X A ∈ two) : X ∩ U ∈ paths z U F b := by
  have w (A) (a : A ∈ nodes U F) : state z (X ∩ U) A = state z X A :=
    state_on (fun i hi => by simp [s.sub a hi]) z
  exact mem_paths.mpr ⟨inter_subset_right,(w _ (root _ _)).trans e,
    fun A a => (w A a).symm ▸ m A a⟩

theorem splitsMem (s : Tree U F) (t : Tree V G)
    (h : X ∈ paths z (U ∪ V) (join U V F G) b)
    {p : ℤ × ℤ} (e : halves z U V X = p) :
    (X ∩ U,X ∩ V) ∈ paths z U F p.1 ×ˢ paths z V G p.2 := by
  have a := (mem_paths.mp h).2.2
  rw [branchNodes] at a
  exact mem_product.mpr ⟨restricts s (congrArg Prod.fst e)
    (fun _ i => a _ (mem_insert_of_mem (mem_union_left _ i))),
    restricts t (congrArg Prod.snd e)
    (fun _ i => a _ (mem_insert_of_mem (mem_union_right _ i)))⟩

theorem rejoin (s : Tree U F) (t : Tree V G) (d : Disjoint U V)
    {p : ℤ × ℤ} (hp : p ∈ below (carry z U V) b)
    (x : X ∈ paths z U F p.1) (y : Y ∈ paths z V G p.2) :
    X ∪ Y ∈ paths z (U ∪ V) (join U V F G) b ∧ halves z U V (X ∪ Y) = p := by
  obtain ⟨sx,ex,mx⟩ := mem_paths.mp x
  obtain ⟨sy,ey,my⟩ := mem_paths.mp y
  have l (A) (a : A ∈ nodes U F) : state z (X ∪ Y) A = state z X A :=
    state_on (fun i hi => by
      have n : i ∉ Y := fun h => disjoint_left.mp d (s.sub a hi) (sy h)
      simp [n]) z
  have r (A) (a : A ∈ nodes V G) : state z (X ∪ Y) A = state z Y A :=
    state_on (fun i hi => by
      have n : i ∉ X := fun h => disjoint_left.mp d (sx h) (t.sub a hi)
      simp [n]) z
  have e : halves z U V (X ∪ Y) = p :=
    Prod.ext ((l _ (root _ _)).trans ex) ((r _ (root _ _)).trans ey)
  rw [below,mem_filter,mem_choices] at hp
  rw [mem_paths,← divides d,e,branchNodes]
  refine ⟨⟨union_subset_union sx sy,hp.2,?_⟩,rfl⟩
  intro A a
  rw [mem_insert,mem_union] at a
  rcases a with rfl|i|i
  · rw [← divides d,e]; exact hp.1.2
  · rw [l _ i]; exact mx _ i
  · rw [r _ i]; exact my _ i

theorem takeBack (d : Disjoint U V) (sx : X ⊆ U) (sy : Y ⊆ V) :
    ((X ∪ Y) ∩ U,(X ∪ Y) ∩ V) = (X,Y) := by
  apply Prod.ext <;> dsimp only <;> ext i <;> simp only [mem_inter,mem_union]
    <;> have a : i ∈ U → i ∈ V → False := fun h => disjoint_left.mp d h
    <;> have l : i ∈ X → i ∈ U := fun h => sx h
    <;> have r : i ∈ Y → i ∈ V := fun h => sy h
    <;> tauto

end Mass.Hierarchy

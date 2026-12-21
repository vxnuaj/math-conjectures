import Covering.Vertex

/-! A copy of the cube graph is only assumed to preserve edges.
Opposite edges of squares give a global direction assignment. -/
open Finset Classical
noncomputable section
namespace Cube.Graph
variable {n d : ℕ}

def flip (x : Word n 2) (i : Fin n) := Function.update x i (1-x i)

lemma ne_bit (v : Fin 2) : 1-v ≠ v :=
  (by decide +kernel : ∀ v : Fin 2, 1-v ≠ v) v

@[simp] lemma flipped (x : Word n 2) (i : Fin n) : flip x i i = 1-x i := by simp [flip]

lemma fixed {j i : Fin n} (x : Word n 2) (h : j ≠ i) : flip x i j = x j := by simp [flip,h]

@[simp] lemma twice (x : Word n 2) (i : Fin n) : flip (flip x i) i = x := by
  funext j
  by_cases h : j = i
  · subst j; rw [flipped,flipped,sub_sub_cancel]
  rw [fixed _ h,fixed _ h]

lemma distinct (x : Word n 2) : Function.Injective (flip x) := by
  intro i j he
  by_contra hn
  exact ne_bit (x i) (by simpa [fixed x hn] using congrFun he i)

lemma commute (x : Word n 2) (i j : Fin n) : flip (flip x i) j = flip (flip x j) i := by
  by_cases h : i = j
  · rw [h]
  funext k
  by_cases hi : k = i
  · subst k; rw [fixed _ h,flipped,flipped,fixed _ h]
  by_cases hj : k = j
  · subst k; rw [flipped,fixed _ (Ne.symm h),fixed _ (Ne.symm h),flipped]
  rw [fixed _ hj,fixed _ hi,fixed _ hi,fixed _ hj]

lemma square {x : Word n 2} {i j k m : Fin n} (h : i ≠ j)
    (hne : flip (flip x i) k ≠ x)
    (he : flip (flip x i) k = flip (flip x j) m) : m = i := by
  have hi : i ≠ k := fun e => hne (by rw [← e,twice])
  by_contra hm
  have hv := congrFun he i
  rw [fixed _ hi,flipped,fixed _ (Ne.symm hm),fixed _ h] at hv
  exact ne_bit _ hv

lemma connected {Y : Type} (f : Word n 2 → Y) (h : ∀ x i, f (flip x i) = f x) (x) :
    f x = f 0 := by
  suffices ∀ A : Finset (Fin n), ∀ y : Word n 2, (∀ i ∉ A, y i = 0) → f y = f 0 from
    this univ x (by simp)
  intro A
  induction A using Finset.induction_on with
  | empty =>
    intro y hy
    have he : y = 0 := funext fun i => hy _ (notMem_empty _)
    rw [he]
  | @insert a A ha ih =>
    intro y hy
    by_cases he : y a = 0
    · apply ih
      intro i hi
      by_cases h' : i = a
      · rwa [h']
      exact hy _ (by simp [hi,h'])
    rw [← h y a]
    apply ih
    intro i hi
    by_cases h' : i = a
    · subst i
      rw [flipped]
      exact (by decide +kernel : ∀ z : Fin 2, z ≠ 0 → 1-z = 0) _ he
    rw [fixed _ h']
    exact hy _ (by simp [hi,h'])

def Copy (f : Word d 2 ↪ Word n 2) :=
  ∀ x i, ∃ j, f (flip x i) = flip (f x) j

def edgeAt (x : Word n 2) (i : Fin n) : Cell (Fin n) 2 :=
  fun j => if j = i then none else some (x j)

def edges (f : Word d 2 ↪ Word n 2) : Set (Cell (Fin n) 2) :=
  {P | ∃ x i j, f (flip x i) = flip (f x) j ∧ edgeAt (f x) j = P}

variable {f : Word d 2 ↪ Word n 2}

theorem directions (h : Copy f) :
    ∃ a : Fin d ↪ Fin n, ∀ x i, f (flip x i) = flip (f x) (a i) := by
  choose c hc using h
  have hi (x : Word d 2) : Function.Injective (c x) := by
    intro i j he
    apply distinct x
    apply f.injective
    rw [hc,hc,he]
  have hp (x : Word d 2) (i j) : c (flip x j) i = c x i := by
    by_cases he : i = j
    · subst j
      apply distinct (f (flip x i))
      rw [← hc,twice,hc,twice]
    apply square (x := f x) (k := c (flip x i) j) ((hi x).ne he)
    · rw [← hc,← hc]
      intro e
      have hm := congrArg (fun y => flip y j) (f.injective e)
      rw [twice] at hm
      exact he (distinct x hm)
    rw [← hc,← hc,← hc,← hc,commute]
  refine ⟨⟨c 0,hi 0⟩,fun x i => ?_⟩
  have he : c x i = c 0 i := connected (fun y => c y i) (fun y j => hp y i j) x
  rw [hc,he]
  rfl

theorem rigid (h : Copy f) :
    ∃ D : Finset (Fin n), D.card = d ∧ (univ.image f = face D (f 0)) ∧
      ↑(row D (f 0) 1) ⊆ edges f := by
  obtain ⟨a,he⟩ := directions h
  let D := univ.image a
  have hd : D.card = d := by rw [show D = univ.image a from rfl,
    card_image_of_injective _ a.injective,card_univ,Fintype.card_fin]
  have hh : univ.image f = face D (f 0) := by
    apply eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨x,_,rfl⟩ := mem_image.mp hy
      apply onFace.mpr
      intro j hj
      apply connected (fun z => f z j) _ x
      intro z i
      have hn : j ≠ a i := fun e => hj (mem_image.mpr ⟨i,mem_univ _,e.symm⟩)
      rw [he,fixed _ hn]
    rw [card_image_of_injective _ f.injective,faceCard,hd,card_univ,Fintype.card_fun,
      Fintype.card_fin,Fintype.card_fin]
  refine ⟨D,hd,hh,?_⟩
  intro P hp
  have h1 := (mem_row.mp hp).1
  obtain ⟨j,hj⟩ := card_eq_one.mp h1
  have hj' : j ∈ stars P := by simp [hj]
  obtain ⟨i,_,rfl⟩ := mem_image.mp (stars_sub hp hj')
  have hP : read P ∈ face D (f 0) :=
    onFace.mpr fun k hk => by simp [read,(mem_row.mp hp).2 k hk]
  rw [← hh] at hP
  obtain ⟨x,_,hx⟩ := mem_image.mp hP
  refine ⟨x,i,a i,he _ _,?_⟩
  rw [hx]
  funext j
  by_cases hn : j = a i
  · subst j; simp [edgeAt,star.mp hj']
  rw [edgeAt,if_neg hn,some_read (by simp [hj,hn])]

end Cube.Graph

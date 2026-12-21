import Ferrers.Lattice
import Mathlib.AlgebraicTopology.SimplicialComplex.Basic

/-!
# The colorful complex

Vertices are tagged by their colors. We use Mathlib's abstract simplicial
complex, with the empty face adjoined in the reduced chain groups.
-/

noncomputable section
open Finset Function
open scoped Classical
namespace Ferrers.Signed

variable {I : Type} [DecidableEq I] {V : I → Type} [∀ i, DecidableEq (V i)]

/-- Each color occurs at most once in the face. -/
def Colorful (t : Finset (Sigma V)) : Prop := Set.InjOn Sigma.fst (t : Set (Sigma V))

def colors (t : Finset (Sigma V)) := t.image Sigma.fst

/-- The vertices indexed by the colors in `s`, with labels from `x`. -/
def face (s : Finset I) (x : Point V) : Finset (Sigma V) :=
  s.image fun i => ⟨i, x i⟩

theorem mem_face {s : Finset I} {x : Point V} {i : I} {a : V i} :
    (⟨i,a⟩ : Sigma V) ∈ face s x ↔ i ∈ s ∧ x i = a := by
  constructor
  · intro h
    obtain ⟨j,hj,e⟩ := mem_image.mp h
    obtain rfl := (Sigma.mk.inj e).1
    exact ⟨hj,eq_of_heq (Sigma.mk.inj e).2⟩
  · rintro ⟨hi,rfl⟩
    exact mem_image_of_mem _ hi

theorem face_colorful (s : Finset I) (x : Point V) : Colorful (face s x) := by
  rintro ⟨i,a⟩ ha ⟨j,b⟩ hb (e : i = j)
  subst j
  rw [← (mem_face.mp ha).2, ← (mem_face.mp hb).2]

@[simp] theorem colors_face (s : Finset I) (x : Point V) :
    colors (face s x) = s := by
  simp [colors,face,image_image,Function.comp_def]

@[simp] theorem card_face (s : Finset I) (x : Point V) : (face s x).card = s.card := by
  rw [← card_image_of_injOn (face_colorful s x)]
  exact congrArg Finset.card (colors_face s x)

theorem face_eq_iff {s : Finset I} {x y : Point V} :
    face s x = face s y ↔ ∀ i ∈ s, x i = y i := by
  constructor
  · intro he i hi
    have hm : (⟨i,y i⟩ : Sigma V) ∈ face s y := mem_face.mpr ⟨hi,rfl⟩
    rw [← he] at hm
    exact (mem_face.mp hm).2
  · intro h
    exact image_congr fun i hi => by rw [h i hi]

theorem erase_face (s : Finset I) (x : Point V) (i : I) :
    (face s x).erase ⟨i,x i⟩ = face (s.erase i) x := by
  ext ⟨k,b⟩
  rw [mem_erase, mem_face, mem_face, mem_erase]
  by_cases h : k = i
  · subst k
    simp [Sigma.mk.injEq, eq_comm]
    exact fun h _ => h
  · simp [Sigma.mk.injEq, h]

variable [Fintype I] [Nontrivial I]

/-- The allowed top faces are `F`. Every smaller colorful face is retained. -/
def delta (F : Finset (Point V)) : AbstractSimplicialComplex (Sigma V) where
  faces := {t | t.Nonempty ∧ Colorful t ∧
    (t.card < Fintype.card I ∨ ∃ x ∈ F, t = face univ x)}
  isRelLowerSet_faces := by
    rintro t ⟨ht,hc,h⟩
    refine ⟨ht, ?_⟩
    intro u hu hn
    refine ⟨hn,hc.mono (coe_subset.mpr hu),?_⟩
    rcases eq_or_ssubset_of_subset hu with rfl | hlt
    · exact h
    · left
      apply (card_lt_card hlt).trans_le
      rw [← card_image_of_injOn hc]
      exact card_le_univ _
  singleton_mem v := by
    refine ⟨singleton_nonempty _, ?_, Or.inl ?_⟩
    · simp [Colorful]
    · rw [card_singleton]
      exact Fintype.one_lt_card

/-- Index for the reduced chain group in degree `k-1`, including `k=0`. -/
abbrev Face (F : Finset (Point V)) (k : ℕ) :=
  {t : Finset (Sigma V) // t.card = k ∧ (t = ∅ ∨ t ∈ delta F)}

theorem lower_skeleton (F : Finset (Point V)) {t : Finset (Sigma V)}
    (h : t.card < Fintype.card I) : (t = ∅ ∨ t ∈ delta F) ↔ Colorful t := by
  constructor
  · rintro (rfl | ht)
    · simp [Colorful]
    · exact ht.2.1
  · intro hc
    exact or_iff_not_imp_left.mpr fun hne =>
      ⟨nonempty_iff_ne_empty.mpr hne, hc, Or.inl h⟩

theorem dimension_bound (F : Finset (Point V)) (k : ℕ) (t : Face F k) :
    k ≤ Fintype.card I := by
  rw [← t.property.1]
  rcases t.property.2 with he | ht
  · simp [he]
  · rw [← card_image_of_injOn ht.2.1]
    exact card_le_univ _

theorem top_mem_iff (F : Finset (Point V)) (x : Point V) :
    face univ x ∈ delta F ↔ x ∈ F := by
  constructor
  · intro h
    rcases h.2.2 with hlt | ⟨y,hy,e⟩
    · simp at hlt
    · have : x = y := funext fun i => face_eq_iff.mp e i (mem_univ _)
      rwa [this]
  · intro h
    exact ⟨image_nonempty.mpr univ_nonempty,face_colorful _ _, Or.inr ⟨x,h,rfl⟩⟩

def top (F : Finset (Point V)) (x : F) : Face F (Fintype.card I) :=
  ⟨face univ x.val, by simp, Or.inr ((top_mem_iff F _).mpr x.property)⟩

theorem top_bijective (F : Finset (Point V)) : Bijective (top F) := by
  have hI := Fintype.one_lt_card (α := I)
  constructor
  · intro x y h
    have he : face univ x.val = face univ y.val := congrArg Subtype.val h
    exact Subtype.ext (funext fun i => face_eq_iff.mp he i (mem_univ _))
  · rintro ⟨t,ht,he | hm⟩
    · subst t
      rw [card_empty] at ht
      omega
    · rcases hm.2.2 with hlt | ⟨x,hx,rfl⟩
      · omega
      · exact ⟨⟨x,hx⟩,rfl⟩

def topEquiv (F : Finset (Point V)) : F ≃ Face F (Fintype.card I) :=
  Equiv.ofBijective _ (top_bijective F)

variable [∀ i, Nonempty (V i)]

omit [Fintype I] [Nontrivial I] in
theorem face_exists {t : Finset (Sigma V)} (h : Colorful t) :
    ∃ x : Point V, t = face (colors t) x := by
  have ex (i : I) : ∃ a : V i, i ∈ colors t → (⟨i,a⟩ : Sigma V) ∈ t := by
    by_cases hi : i ∈ colors t
    · obtain ⟨⟨j,b⟩,hb,rfl⟩ := mem_image.mp hi
      exact ⟨b,fun _ => hb⟩
    · exact ⟨Classical.arbitrary _,fun hh => (hi hh).elim⟩
  choose x hx using ex
  refine ⟨x,?_⟩
  ext ⟨i,a⟩
  rw [mem_face]
  constructor
  · intro ha
    have hi : i ∈ colors t := mem_image_of_mem Sigma.fst ha
    exact ⟨hi,eq_of_heq (Sigma.mk.inj (h (hx i hi) ha rfl)).2⟩
  · rintro ⟨hi,rfl⟩
    exact hx i hi

theorem complete_iff (t : Finset (Sigma V)) [∀ i, Fintype (V i)] :
    (t = ∅ ∨ t ∈ delta (V := V) univ) ↔ Colorful t := by
  by_cases ht : t.card < Fintype.card I
  · exact lower_skeleton _ ht
  constructor
  · rintro (rfl | h)
    · simp at ht
    · exact h.2.1
  · intro h
    obtain ⟨x,hx⟩ := face_exists h
    have he : colors t = univ := eq_of_subset_of_card_le (subset_univ _) (by
      rw [colors,card_image_of_injOn h,card_univ]
      exact le_of_not_gt ht)
    rw [he] at hx
    rw [hx]
    exact Or.inr ((top_mem_iff _ _).mpr (mem_univ _))

end Ferrers.Signed

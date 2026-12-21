import Signed.Faces

/-! The ridge coordinates and the faces just below the ridges. -/

noncomputable section
open Finset Function
open scoped Classical
namespace Ferrers.Signed

variable {I : Type} [Fintype I] [DecidableEq I] [Nontrivial I] {V : I → Type}
  [∀ i, DecidableEq (V i)] [∀ i, Nonempty (V i)]

def lineRidge (i : I) (x : Point V) : Ridge V := ⟨i, Law.line i x⟩

omit [Fintype I] [Nontrivial I] [DecidableEq I] [∀ i, DecidableEq (V i)] in
theorem ridge_repr (r : Ridge V) : ∃ i x, r = lineRidge i x := by
  obtain ⟨i,l⟩ := r
  let e := Equiv.piSplitAt i V
  let a := Classical.arbitrary (V i)
  have h : Law.line i (e.symm (a,l)) = l := congrArg Prod.snd (e.apply_symm_apply (a,l))
  exact ⟨i,e.symm (a,l),by rw [lineRidge,h]⟩

def ridgeSet (r : Ridge V) : Finset (Sigma V) :=
  face (univ.erase r.1) ((Equiv.piSplitAt r.1 V).symm (Classical.arbitrary _,r.2))

omit [Nontrivial I] in
theorem ridge_line (i : I) (x : Point V) :
    ridgeSet (lineRidge i x) = face (univ.erase i) x := by
  let e := Equiv.piSplitAt i V
  let a := Classical.arbitrary (V i)
  have h : Law.line i (e.symm (a,Law.line i x)) = Law.line i x :=
    congrArg Prod.snd (e.apply_symm_apply (a,Law.line i x))
  apply face_eq_iff.mpr
  intro k hk
  exact congrFun h ⟨k,(mem_erase.mp hk).1⟩

omit [Nontrivial I] in
theorem ridge_contains_iff (r : Ridge V) (x : Point V) :
    ridgeSet r ⊆ face univ x ↔ Law.line r.1 x = r.2 := by
  obtain ⟨i,y,rfl⟩ := ridge_repr r
  rw [ridge_line]
  change _ ↔ Law.line i x = Law.line i y
  constructor
  · intro h
    funext k
    exact (mem_face.mp (h (mem_face.mpr ⟨mem_erase.mpr ⟨k.property,mem_univ _⟩,rfl⟩))).2
  · intro h
    rintro ⟨k,b⟩ hb
    obtain ⟨hk,rfl⟩ := mem_face.mp hb
    exact mem_face.mpr ⟨mem_univ _,congrFun h ⟨k,(mem_erase.mp hk).1⟩⟩

omit [Nontrivial I] in
theorem ridge_injective : Injective (ridgeSet (V := V)) := by
  intro r t he
  obtain ⟨i,x,rfl⟩ := ridge_repr r
  obtain ⟨j,y,rfl⟩ := ridge_repr t
  rw [ridge_line,ridge_line] at he
  have e := congrArg colors he
  rw [colors_face,colors_face] at e
  have h : i = j := by
    by_contra hn
    have hi : i ∈ (univ : Finset I).erase j := mem_erase.mpr ⟨hn,mem_univ _⟩
    rw [← e] at hi
    exact notMem_erase _ _ hi
  subst j
  have hxy : Law.line i x = Law.line i y := by
    funext k
    exact face_eq_iff.mp he k.val (mem_erase.mpr ⟨k.property,mem_univ _⟩)
  rw [lineRidge,lineRidge,hxy]

theorem ridge_bijective (F : Finset (Point V)) :
    ∀ t : Face F (Fintype.card I - 1), ∃! r : Ridge V, ridgeSet r = t.val := by
  have hI := Fintype.one_lt_card (α := I)
  rintro ⟨t,ht,h⟩
  have hc := (lower_skeleton F (t := t) (by omega)).mp h
  obtain ⟨x,hx⟩ := face_exists hc
  have hcard : (colors t)ᶜ.card = 1 := by
    rw [card_compl, colors, card_image_of_injOn hc, ht]
    omega
  obtain ⟨i,hi⟩ := card_eq_one.mp hcard
  have he : colors t = univ.erase i := by
    ext k
    have hk := Finset.ext_iff.mp hi k
    simp at hk
    simp [← hk]
  rw [he] at hx
  have hr := (ridge_line i x).trans hx.symm
  exact ⟨lineRidge i x,hr,fun _ h' => ridge_injective (h'.trans hr.symm)⟩

def ridge (F : Finset (Point V)) (r : Ridge V) : Face F (Fintype.card I - 1) :=
  ⟨ridgeSet r, by simp [ridgeSet], by
    have hI := Fintype.one_lt_card (α := I)
    apply (lower_skeleton F (by simp [ridgeSet]; omega)).mpr
    exact face_colorful _ _⟩

def ridgeEquiv (F : Finset (Point V)) : Ridge V ≃ Face F (Fintype.card I - 1) :=
  Equiv.ofBijective (ridge F) (by
    constructor
    · exact fun _ _ h => ridge_injective (congrArg Subtype.val h)
    · intro t
      obtain ⟨r,hr,-⟩ := ridge_bijective F t
      exact ⟨r,Subtype.ext hr⟩)

/-- A face missing exactly two colors. At two colors this is the empty face. -/
def pairFace (i j : I) (x : Point V) :=
  face ((univ.erase i).erase j) x

omit [Nontrivial I] [∀ i, Nonempty (V i)] in
theorem pair_swap (i j : I) (x : Point V) : pairFace i j x = pairFace j i x := by
  rw [pairFace,pairFace,erase_right_comm]

omit [∀ i, Nonempty (V i)] in
def lower (F : Finset (Point V)) (i j : I) (h : i ≠ j) (x : Point V) :
    Face F (Fintype.card I - 2) :=
  ⟨pairFace i j x, by
    have hI := Fintype.one_lt_card (α := I)
    have hc : (pairFace i j x).card = Fintype.card I - 2 := by
      rw [pairFace, card_face, card_erase_of_mem (mem_erase.mpr ⟨h.symm,mem_univ _⟩),
        card_erase_of_mem (mem_univ _),card_univ]
      omega
    exact ⟨hc,(lower_skeleton F (by omega)).mpr (face_colorful _ _)⟩⟩

theorem lower_repr (F : Finset (Point V)) (t : Face F (Fintype.card I - 2)) :
    ∃ i j, ∃ h : i ≠ j, ∃ x, t = lower F i j h x := by
  have hI := Fintype.one_lt_card (α := I)
  have ht := t.property.1
  have hc := (lower_skeleton F (t := t.val) (by omega)).mp t.property.2
  obtain ⟨x,hx⟩ := face_exists hc
  have hcard : (colors t.val)ᶜ.card = 2 := by
    rw [card_compl, colors, card_image_of_injOn hc, ht]
    omega
  obtain ⟨i,j,h,hi⟩ := card_eq_two.mp hcard
  have he : colors t.val = (univ.erase i).erase j := by
    ext k
    have hk := Finset.ext_iff.mp hi k
    simp at hk
    simp
    tauto
  rw [he] at hx
  exact ⟨i,j,h,x,Subtype.ext hx⟩

end Ferrers.Signed

import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod

/-! Intersections with a test triple. We count triples meeting each of
two prescribed sets in two points by distinguishing the number of
points used from their intersection. -/
open Finset
noncomputable section
namespace Covers.Product.Triangle
variable {W : Type} [DecidableEq W]

/-- Pairs of disjoint choices can be recovered from their union. -/
def merge (P Q : Finset (Finset W)) :=
  (P ×ˢ Q).image fun z => z.1 ∪ z.2

lemma merge_card {P Q : Finset (Finset W)} (U : Finset W)
    (hp : ∀ p ∈ P, p ⊆ U) (hq : ∀ q ∈ Q, Disjoint q U) :
    (merge P Q).card = P.card * Q.card := by
  have recov (x : Finset W × Finset W) (h : x ∈ P ×ˢ Q) :
      ((x.1 ∪ x.2) ∩ U, (x.1 ∪ x.2) \ U) = x := by
    obtain ⟨hp',hq'⟩ := mem_product.mp h
    have a := hp _ hp'
    have b := disjoint_left.mp (hq _ hq')
    ext v <;> simp <;> grind
  rw [merge,card_image_of_injOn,card_product]
  intro x hx y hy e
  exact (recov _ hx).symm.trans ((congrArg (fun z => (z ∩ U, z \ U)) e).trans (recov _ hy))

def passes (T A : Finset W) :=
  (T.powersetCard 3).filter fun s => (s ∩ A).card = 2

lemma mem_passes {T A s : Finset W} :
    s ∈ passes T A ↔ (s ⊆ T ∧ s.card = 3) ∧ (s ∩ A).card = 2 := by
  simp only [passes,mem_filter,mem_powersetCard]

lemma passes_card {T A : Finset W} (ha : A ⊆ T) :
    (passes T A).card = A.card.choose 2 * (T.card - A.card) := by
  have e : passes T A = merge (A.powersetCard 2) ((T \ A).powersetCard 1) := by
    ext s
    simp only [mem_passes,merge,mem_image,mem_product,mem_powersetCard,Prod.exists]
    constructor
    · rintro ⟨⟨hs,h⟩,h'⟩
      have r := card_sdiff_add_card_inter s A
      exact ⟨s ∩ A,s \ A,⟨⟨inter_subset_right,h'⟩,
        sdiff_subset_sdiff_left _ hs,by omega⟩,by rw [union_comm,sdiff_union_inter]⟩
    rintro ⟨x,y,⟨⟨hx,cx⟩,hy,cy⟩,rfl⟩
    have d := disjoint_of_subset_left hy sdiff_disjoint
    have eq : (x ∪ y) ∩ A = x := by
      ext i
      have := disjoint_left.mp d
      simp
      grind
    rw [eq,card_union_of_disjoint (disjoint_of_subset_left hx d.symm),cx,cy]
    exact ⟨⟨union_subset (hx.trans ha) (hy.trans sdiff_subset),rfl⟩,rfl⟩
  rw [e, merge_card A (fun p hp => (mem_powersetCard.mp hp).1)
    (fun q hq => disjoint_of_subset_left (mem_powersetCard.mp hq).1 sdiff_disjoint),
    card_powersetCard,card_powersetCard, Nat.choose_one_right,card_sdiff_of_subset ha]

def joint (n k j : ℕ) := j.choose 2 * (n - (k+k-j)) + j * ((k-j) * (k-j))

lemma joint_count {T A B : Finset W} (ha : A ⊆ T) (hb : B ⊆ T)
    (eq : A.card = B.card) :
    joint T.card A.card (A ∩ B).card ≤ (passes T A ∩ passes T B).card := by
  let I := A ∩ B
  let X := A \ B
  let Y := B \ A
  let Z := T \ (A ∪ B)
  let F := merge (I.powersetCard 2) (Z.powersetCard 1)
  let H := merge (X.powersetCard 1) (Y.powersetCard 1)
  let L := merge (I.powersetCard 1) H
  have f : F.card = I.card.choose 2 * Z.card := by
    unfold F
    rw [merge_card I (fun _ hp => (mem_powersetCard.mp hp).1) (by
      intro s hs
      exact disjoint_of_subset_left (mem_powersetCard.mp hs).1
        (disjoint_of_subset_right (inter_subset_left.trans subset_union_left) sdiff_disjoint)),
      card_powersetCard, card_powersetCard, Nat.choose_one_right]
  have h : H.card = X.card * Y.card := by
    unfold H
    rw [merge_card A (fun _ hp => (mem_powersetCard.mp hp).1.trans sdiff_subset)
        (fun _ hq => disjoint_of_subset_left (mem_powersetCard.mp hq).1 sdiff_disjoint),
      card_powersetCard, card_powersetCard, Nat.choose_one_right, Nat.choose_one_right]
  have l : L.card = I.card * (X.card * Y.card) := by
    unfold L
    rw [merge_card I (fun _ hp => (mem_powersetCard.mp hp).1) (by
      intro s hs
      obtain ⟨⟨x,y⟩,hxy,rfl⟩ := mem_image.mp hs
      obtain ⟨hx,hy⟩ := mem_product.mp hxy
      exact disjoint_union_left.mpr
        ⟨disjoint_of_subset_left (mem_powersetCard.mp hx).1
          (disjoint_of_subset_right inter_subset_right sdiff_disjoint),
        disjoint_of_subset_left (mem_powersetCard.mp hy).1
          (disjoint_of_subset_right inter_subset_left sdiff_disjoint)⟩),
      card_powersetCard, Nat.choose_one_right, h]
  have f_ok (s) (hs : s ∈ F) :
      s ∈ passes T A ∩ passes T B ∧ (s ∩ I).card = 2 := by
    obtain ⟨⟨x,y⟩,hxy,rfl⟩ := mem_image.mp hs
    simp only [mem_product,mem_powersetCard] at hxy
    obtain ⟨⟨hx,cx⟩,hy,cy⟩ := hxy
    simp only [I,Z,subset_iff,mem_inter,mem_sdiff,mem_union] at hx hy
    have da : (x ∪ y) ∩ A = x := by ext i; simp; grind
    have db : (x ∪ y) ∩ B = x := by ext i; simp; grind
    have di : (x ∪ y) ∩ I = x := by ext i; simp [I]; grind
    have d : Disjoint x y := by rw [disjoint_left]; grind
    have sub : x ∪ y ⊆ T := by
      simp only [subset_iff,mem_union] at ha ⊢
      grind
    simp only [mem_inter,mem_passes,da,db,di,sub,card_union_of_disjoint d,cx,cy]
    decide
  have l_ok (s) (hs : s ∈ L) :
      s ∈ passes T A ∩ passes T B ∧ (s ∩ I).card = 1 := by
    obtain ⟨⟨p,q⟩,hpq,rfl⟩ := mem_image.mp hs
    obtain ⟨hp,hq⟩ := mem_product.mp hpq
    obtain ⟨⟨x,y⟩,hxy,rfl⟩ := mem_image.mp hq
    obtain ⟨hp,cp⟩ := mem_powersetCard.mp hp
    simp only [mem_product,mem_powersetCard] at hxy
    obtain ⟨⟨hx,cx⟩,hy,cy⟩ := hxy
    simp only [I,X,Y,subset_iff,mem_inter,mem_sdiff] at hp hx hy
    have da : (p ∪ (x ∪ y)) ∩ A = p ∪ x := by ext i; simp; grind
    have db : (p ∪ (x ∪ y)) ∩ B = p ∪ y := by ext i; simp; grind
    have di : (p ∪ (x ∪ y)) ∩ I = p := by ext i; simp [I]; grind
    have d : Disjoint x y := by rw [disjoint_left]; grind
    have dx : Disjoint p x := by rw [disjoint_left]; grind
    have dy : Disjoint p y := by rw [disjoint_left]; grind
    have dp := disjoint_union_right.mpr ⟨dx,dy⟩
    have sub : p ∪ (x ∪ y) ⊆ T := by
      simp only [subset_iff,mem_union] at ha hb ⊢
      grind
    simp only [mem_inter,mem_passes,da,db,di,sub,card_union_of_disjoint dp,
      card_union_of_disjoint dx,card_union_of_disjoint dy,card_union_of_disjoint d,cx,cy,cp]
    decide
  have d : Disjoint F L := by
    intro s hs h v hv
    have a := (f_ok v (hs hv)).2
    have b := (l_ok v (h hv)).2
    omega
  have c : F ∪ L ⊆ passes T A ∩ passes T B :=
    union_subset (fun _ hs => (f_ok _ hs).1) (fun _ hs => (l_ok _ hs).1)
  have k := card_le_card c
  rw [card_union_of_disjoint d,f,l] at k
  have x : X.card = A.card - I.card := by
    unfold X I
    have := card_sdiff_add_card_inter A B
    omega
  have y : Y.card = A.card - I.card := by
    unfold Y I
    rw [inter_comm]
    have := card_sdiff_add_card_inter B A
    omega
  have z : Z.card = T.card - (A.card + A.card - I.card) := by
    unfold Z I
    rw [card_sdiff_of_subset (union_subset ha hb)]
    have := card_union_add_card_inter A B
    omega
  rw [x,y,z] at k
  exact k
end Covers.Product.Triangle

import Covering.Cube
import Covering.Sampling

/-! A cell is a word with one extra symbol for a moving star.
The outside assignment of a row is immaterial on the free coordinates. -/
open Finset
noncomputable section
namespace Cube

abbrev Cell (I : Type) (q : ℕ) := I → Option (Fin q)
def number (q d l : ℕ) := d.choose l * q^(d-l)

variable {I : Type} [Fintype I] [DecidableEq I] {q : ℕ} [NeZero q]

def stars (P : Cell I q) := univ.filter fun i => P i = none
def live (P : Cell I q) := univ.filter fun i => P i ≠ some 0
def bottom (P : Cell I q) := live P \ stars P
def read (P : Cell I q) := fun i => (P i).getD 0
def layer (I : Type) [Fintype I] [DecidableEq I] (q l : ℕ) :=
  (univ : Finset (Cell I q)).filter fun P => (stars P).card = l

def row (D : Finset I) (x : I → Fin q) (l : ℕ) :=
  (layer I q l).filter fun P => ∀ i, i ∉ D → P i = some (x i)

def meet (S : Finset (Cell I q)) (d l t : ℕ) :=
  ∀ D : Finset I, D.card = d → ∀ x : I → Fin q, t ≤ (S ∩ row D x l).card

omit [DecidableEq I] [NeZero q] in
@[simp] lemma star {P : Cell I q} {i} : i ∈ stars P ↔ P i = none := by simp [stars]
omit [DecidableEq I] in
@[simp] lemma active {P : Cell I q} {i} : i ∈ live P ↔ P i ≠ some 0 := by simp [live]
@[simp] lemma fixed {P : Cell I q} {i} : i ∈ bottom P ↔ P i ≠ some 0 ∧ P i ≠ none := by
  simp [bottom]
omit [NeZero q] in
@[simp] lemma mem_layer {P : Cell I q} {l} : P ∈ layer I q l ↔ (stars P).card = l := by
  simp [layer]
omit [NeZero q] in
@[simp] lemma mem_row {P : Cell I q} {D : Finset I} {x : I → Fin q} {l} :
    P ∈ row D x l ↔ (stars P).card = l ∧ ∀ i, i ∉ D → P i = some (x i) := by
  simp [row]

omit [DecidableEq I] in
lemma star_live (P : Cell I q) : stars P ⊆ live P :=
  fun _ h => active.mpr (by rw [star.mp h]; simp)

lemma bottom_card (P : Cell I q) :
    (bottom P).card + (stars P).card = (live P).card := by
  rw [bottom,card_sdiff_of_subset (star_live _),Nat.sub_add_cancel (card_le_card (star_live _))]

omit [DecidableEq I] in
lemma some_read {P : Cell I q} {i} (h : i ∉ stars P) : some (read P i) = P i := by
  simp only [star] at h
  unfold read
  cases hh : P i <;> simp_all

lemma cell_ext {P Q : Cell I q} (h : stars P = stars Q) (he : read P = read Q) : P = Q := by
  funext i
  by_cases hi : i ∈ stars P
  · exact (star.mp hi).trans (star.mp (h ▸ hi : i ∈ stars Q)).symm
  rw [← some_read hi,← some_read (show i ∉ stars Q from h ▸ hi),he]

omit [NeZero q] in
lemma stars_sub {P : Cell I q} {D : Finset I} {x : I → Fin q} {l} (h : P ∈ row D x l) :
    stars P ⊆ D := by
  intro i hi
  by_contra hn
  have he := (mem_row.mp h).2 i hn
  rw [star.mp hi] at he
  contradiction

def fill (D A : Finset I) (x : I → Fin q) (y : ↥(D \ A) → Fin q) : Cell I q :=
  fun i => if h : i ∈ D \ A then some (y ⟨i,h⟩) else if i ∈ A then none else some (x i)

omit [NeZero q] in
lemma fill_stars (D A : Finset I) (x : I → Fin q) (y : ↥(D \ A) → Fin q) :
    stars (fill D A x y) = A := by
  ext i
  by_cases hi : i ∈ A <;> by_cases hd : i ∈ D <;> simp [fill,hi,hd]

omit [NeZero q] in
lemma fill_mem {D A : Finset I} (h : A ⊆ D) (x : I → Fin q) (y : ↥(D \ A) → Fin q) :
    fill D A x y ∈ row D x A.card := by
  refine mem_row.mpr ⟨by rw [fill_stars],fun i hi => ?_⟩
  simp [fill,hi,mt (@h i) hi]

omit [Fintype I] in
lemma read_fill {D A : Finset I} (x : I → Fin q) (y : ↥(D \ A) → Fin q) (i : ↥(D \ A)) :
    read (fill D A x y) i.val = y i := by simp [read,fill,i.property]

lemma fill_read {P : Cell I q} {D : Finset I} {x : I → Fin q} {l} (h : P ∈ row D x l) :
    fill D (stars P) x (fun i => read P i.val) = P := by
  funext i
  by_cases ha : i ∈ stars P
  · simp [fill,ha,star.mp ha]
  by_cases hd : i ∈ D
  · simp [fill,hd,ha,some_read ha]
  simp [fill,hd,ha,(mem_row.mp h).2 i hd]

lemma row_star_card (D : Finset I) (x : I → Fin q) (l) (A) (ha : A ∈ D.powersetCard l) :
    ((row D x l).filter fun P => stars P = A).card = q^(D.card-l) := by
  obtain ⟨hs,rfl⟩ := mem_powersetCard.mp ha
  have e : (univ : Finset (↥(D \ A) → Fin q)).card = q^(D.card-A.card) := by
    rw [card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,card_sdiff_of_subset hs]
  rw [← e]
  symm
  apply card_bij (fun y _ => fill D A x y)
  · exact fun y _ => mem_filter.mpr ⟨fill_mem hs x y, fill_stars ..⟩
  · intro y _ z _ h
    funext i
    rw [← read_fill x y i,h,read_fill]
  intro P h
  obtain ⟨h,rfl⟩ := mem_filter.mp h
  exact ⟨_,mem_univ _,fill_read h⟩

theorem row_card (D : Finset I) (x : I → Fin q) (l) :
    (row D x l).card = number q D.card l := by
  have hh : Set.MapsTo stars (row D x l : Set (Cell I q)) (D.powersetCard l) :=
    fun _ hp => mem_powersetCard.mpr ⟨stars_sub hp,(mem_row.mp hp).1⟩
  rw [card_eq_sum_card_fiberwise hh,sum_const_nat (row_star_card D x l),card_powersetCard,number]

omit [NeZero q] in
lemma row_layer (D : Finset I) (x : I → Fin q) (l) : row D x l ⊆ layer I q l :=
  filter_subset _ _

lemma layer_card (I : Type) [Fintype I] [DecidableEq I] (q : ℕ) [NeZero q] (l : ℕ) :
    (layer I q l).card = number q (Fintype.card I) l := by
  have h : row univ (fun _ : I => (0 : Fin q)) l = layer I q l := by ext P; simp
  rw [← h,row_card,card_univ]

lemma number_pos {d l : ℕ} (h : l ≤ d) : 0 < number q d l :=
  Nat.mul_pos (Nat.choose_pos h) (by have := NeZero.pos q; positivity)

end Cube

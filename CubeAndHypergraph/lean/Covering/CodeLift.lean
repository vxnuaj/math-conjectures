import Covering.Syndrome
import Covering.Alphabet

/-! Split the letters of a moving-star cell. On a rainbow row the
syndrome of the second component can be prescribed after the first
component, including its stars, is fixed. -/
noncomputable section
open Finset
namespace Cube.Code
variable {n s q r k d l m u : ℕ} [NeZero r]

def first (F : Fin q → Fin r × Fin k) (z : Word n r) (P : Cell (Fin n) q) :
    Cell (Fin n) r := fun i => (P i).map fun a => z i + (F a).1

def base (F : Fin q → Fin r × Fin k) (z : Word n r) (x : Word n q) : Word n r :=
  fun i => z i + (F (x i)).1

omit [NeZero r] in
lemma first_stars (F : Fin q → Fin r × Fin k) (z : Word n r) (P : Cell (Fin n) q) :
    stars (first F z P) = stars P := by
  ext i
  simp [first]

variable [NeZero q]

def second (F : Fin q → Fin r × Fin k) (P : Cell (Fin n) q) : Word n k :=
  fun i => (F (read P i)).2

lemma lift {F : Fin q → Fin r × Fin k} (hF : Function.Surjective F) (z : Word n r)
    {D : Finset (Fin n)} (x : Word n q)
    {R : Cell (Fin n) r} (hr : R ∈ row D (base F z x) l)
    (y : Word n k)
    (hy : y ∈ face (D \ stars R) (fun i => if i ∈ stars R then (F 0).2 else (F (x i)).2)) :
    ∃ P ∈ row D x l, first F z P = R ∧ second F P = y := by
  choose g hg using hF
  let w := fun i : ↥(D \ stars R) => g (read R i.val - z i.val, y i.val)
  let P := fill D (stars R) x w
  have h := fill_mem (stars_sub hr) x w
  rw [(mem_row.mp hr).1] at h
  refine ⟨P,h,?_,?_⟩
  · funext i
    by_cases hi : i ∈ D \ stars R
    · have hh := (mem_sdiff.mp hi).2
      change Option.map _ (P i) = R i
      rw [← some_read hh]
      simp [P,fill,hi,w,hg]
    have he : i ∉ D ∨ i ∈ stars R := by
      by_cases hD : i ∈ D
      · exact Or.inr (by by_contra hh; exact hi (mem_sdiff.mpr ⟨hD,hh⟩))
      exact Or.inl hD
    rcases he with he|he
    · simp [first,(mem_row.mp h).2 i he,(mem_row.mp hr).2 i he,base,P]
    simp [first,P,fill,hi,he,star.mp he]
  funext i
  by_cases hi : i ∈ D \ stars R
  · rw [second,show read P i = w ⟨i,hi⟩ from read_fill x w ⟨i,hi⟩]
    simp [w,hg]
  rw [onFace.mp hy i hi]
  by_cases he : i ∈ stars R <;> simp [second,P,read,fill,hi,he]

def restrict (F : Fin q → Fin r × Fin k) (z : Word n r)
    (S : Finset (Cell (Fin n) r)) (l : ℕ) :=
  (layer (Fin n) q l).filter fun P => first F z P ∈ S

def select (F : Fin q → Fin r × Fin k) (z : Word n r)
    (S : Finset (Cell (Fin n) r)) (l : ℕ)
    (C : Word n k → Fin (k^m)) (T : Finset (Fin (k^m))) :=
  (restrict F z S l).filter fun P => C (second F P) ∈ T

theorem lift_hits {F : Fin q → Fin r × Fin k} (hF : Function.Surjective F) (z : Word n r)
    {S : Finset (Cell (Fin n) r)} (hs : meet S d l u)
    {f : Fin n → Fin s} {C : Word n k → Fin (k^(d-l))}
    (hc : separates f (d-l) k C) (T : Finset (Fin (k^(d-l))))
    (D : Finset (Fin n)) (hd : D.card = d) (hf : Set.InjOn f ↑D) (x : Word n q) :
    u*T.card ≤ (select F z S l C T ∩ row D x l).card := by
  apply (Nat.mul_le_mul_right _ (hs D hd (base F z x))).trans
  rw [← card_product]
  apply card_le_card_of_surjOn (fun P => (first F z P, C (second F P)))
  rintro ⟨R,w⟩ hw
  obtain ⟨hR,hw'⟩ := mem_product.mp hw
  obtain ⟨hS,hr⟩ := mem_inter.mp hR
  have hD : (D \ stars R).card = d-l := by
    rw [card_sdiff_of_subset (stars_sub hr),hd,(mem_row.mp hr).1]
  have hi : Set.InjOn f ↑(D \ stars R) :=
    hf.mono (show (↑(D \ stars R) : Set (Fin n)) ⊆ ↑D from fun _ h => (mem_sdiff.mp h).1)
  obtain ⟨y,hy,he⟩ := onto hc hD hi
    (fun i => if i ∈ stars R then (F 0).2 else (F (x i)).2) w
  obtain ⟨P,hP,h1,h2⟩ := lift hF z x hr y hy
  refine ⟨P,mem_inter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨row_layer _ _ _ hP,?_⟩,?_⟩,hP⟩,?_⟩
  · rwa [h1]
  · rwa [h2,he]
  simp [h1,h2,he]

end Cube.Code

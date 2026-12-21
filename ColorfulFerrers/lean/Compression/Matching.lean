import Compression.Shape
open Finset Function
open scoped Classical
noncomputable section
namespace Ferrers.Stab.Compression

variable {r : ℕ} {B : Finset ℕ} (hr : ∀ b ∈ B, b < r)
    (free : ∀ b ∈ B, ∀ c ∈ B, ∀ e ∈ B, c+e = 2*b → c = b)

def leftSlot (_h : ∀ b ∈ B, b < r) (s : Fin r) (b : ↥B) : Fin (4*r) :=
  ⟨r + s.val - b.val, by have := s.isLt; omega⟩
def rightSlot (h : ∀ b ∈ B, b < r) (s : Fin r) (b : ↥B) : Fin (4*r) :=
  ⟨2*r + s.val + b.val, by have := h b.val b.property;omega⟩

include hr in
theorem separate (s u : Fin r) (b c : ↥B) :
    leftSlot hr s b ≠ rightSlot hr u c := by
  intro h
  have e := congrArg Fin.val h
  simp only [leftSlot,rightSlot] at e
  omega

include hr in
theorem inj_left (s : Fin r) : Injective (leftSlot hr s) := by
  intro b c eq
  have e := congrArg Fin.val eq
  simp only [leftSlot] at e
  have := hr b.val b.property
  have := hr c.val c.property
  apply Subtype.ext;omega

include hr in
theorem inj_right (s : Fin r) : Injective (rightSlot hr s) := by
  intro b c eq
  have e := congrArg Fin.val eq
  simp only [rightSlot] at e
  apply Subtype.ext;omega

variable {A : Type} (f : Fin (4*r) ↪ A)

def boundary (h : ∀ b ∈ B, b < r) (s : Fin r) (y : A) : Prop :=
  (∃ b : ↥B, y = f (leftSlot h s b)) ∨
  ((∃ (u : Fin r) (b : ↥B), y = f (rightSlot h u b)) ∧
    ∀ b : ↥B, y ≠ f (rightSlot h s b))

theorem left_in (s : Fin r) (b : ↥B) :
    boundary f hr s (f (leftSlot hr s b)) := .inl ⟨b,rfl⟩

theorem right_out (s : Fin r) (b : ↥B) :
    ¬ boundary f hr s (f (rightSlot hr s b)) := by
  rintro (⟨c,h⟩|⟨_,h⟩)
  · exact separate hr _ _ _ _ (f.injective h.symm)
  exact h b rfl

include free in
theorem edge_mono (s u : Fin r) (ne : u ≠ s) (b : ↥B) :
    boundary f hr u (f (leftSlot hr s b)) → boundary f hr u (f (rightSlot hr s b)) := by
  rintro (⟨c,h⟩|⟨⟨v,c,h⟩,_⟩)
  · refine .inr ⟨⟨s,b,rfl⟩,?_⟩
    intro e g
    have hl := congrArg Fin.val (f.injective h)
    have hg := congrArg Fin.val (f.injective g)
    simp only [leftSlot,rightSlot] at hl hg
    have := hr b.val b.property
    have := hr c.val c.property
    have eq := free _ b.property _ c.property _ e.property (by omega)
    apply ne
    apply Fin.ext; omega
  exact (separate hr _ _ _ _ (f.injective h)).elim

end Ferrers.Stab.Compression

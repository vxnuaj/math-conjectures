import Compression.Matching
import Compression.Embedding
import Compression.Upper
open Finset Function
open scoped Classical
noncomputable section
namespace Ferrers.Stab.Compression


variable {m n : ℕ} {B : Finset ℕ}
    (f : Fin n → (Fin (4*n^m) ↪ Tail m n))
    (hf : ∀ l b, height (f l b) = level m l)
    (hr : ∀ b ∈ B, b < n^m)
    (free : ∀ b ∈ B, ∀ c ∈ B, ∀ e ∈ B, c+e = 2*b → c = b)

def family (h : ∀ b ∈ B, b < n^m) : Rel (Shape m n) := fun x =>
  let a : Label m n := x none
  let y : Tail m n := fun j => x (some j)
  height y < level m a.1 ∨
    height y = level m a.1 ∧ boundary (f a.1) h a.2 y

theorem family_pack (a : Label m n) (y : Tail m n) :
    family f hr (pack a y) ↔ height y < level m a.1 ∨
      height y = level m a.1 ∧ boundary (f a.1) hr a.2 y := Iff.rfl

theorem family_ample : Ample univ (family f hr) := by
  apply ample_of_tail
  intro a b c le e
  rcases le.eq_or_lt with eq|lt
  · rw [eq];exact e
  rw [family_pack] at e ⊢
  exact .inl ((height_strict lt).trans_le (e.elim le_of_lt (fun h => h.1.le)))

def low (a : Label m n) (b : ↥B) := f a.1 (leftSlot hr a.2 b)
def high (a : Label m n) (b : ↥B) := f a.1 (rightSlot hr a.2 b)

include hf in
theorem edge_bits (a : Label m n) (b : ↥B) :
    family f hr (pack a (low f hr a b)) ∧ ¬family f hr (pack a (high f hr a b)) := by
  simp only [family_pack,low,high,hf,lt_self_iff_false,false_or,true_and]
  exact ⟨left_in hr (f a.1) a.2 b,right_out hr (f a.1) a.2 b⟩

include hf free in
theorem other_bits (a u : Label m n) (ne : u ≠ a) (b : ↥B) :
    family f hr (pack u (low f hr a b)) → family f hr (pack u (high f hr a b)) := by
  simp only [family_pack,low,high,hf]
  rintro (hlt|⟨eq,z⟩)
  · exact .inl hlt
  have e : a.1 = u.1 := Fin.ext (Nat.add_left_cancel eq)
  have ne' : u.2 ≠ a.2 := fun he => ne (Prod.ext e.symm he)
  rw [← e] at z ⊢
  exact .inr ⟨rfl,edge_mono hr free (f a.1) _ _ ne' b z⟩

include hf free in
theorem force_error (A : Finset (Label m n)) (F : Label m n → (Label m n → Prop) → Prop)
    (hF : uses (V := Shape m n) none A F) (a : Label m n) (ha : a ∉ A) :
    ∃ g : (↥B) ↪ Tail m n, ∀ b,
      ¬(family f hr (pack a (g b)) ↔ extend (V := Shape m n) none F (family f hr) (pack a (g b))) := by
  let P := family f hr
  let Q := extend (V := Shape m n) none F P
  let E := fun y => ¬(P (pack a y) ↔ Q (pack a y))
  have bad (b : ↥B) : E (low f hr a b) ∨ E (high f hr a b) := by
    let L := fun u => P (pack u (low f hr a b))
    let R := fun u => P (pack u (high f hr a b))
    have mono : F a L → F a R := by
      intro h
      have sub : (fun u => u ∈ A ∧ L u) ≤ R :=
        fun u hu => other_bits f hf hr free a u (fun e => ha (e ▸ hu.1)) b hu.2
      apply hF.1 a sub
      exact (hF.2 a L _ (fun u hu => ⟨fun g => ⟨hu,g⟩,And.right⟩)).mp h
    have hl : Q (pack a (low f hr a b)) → Q (pack a (high f hr a b)) := by
      simp only [Q,extend,pack_none,update_pack];exact mono
    have e := edge_bits f hf hr a b
    unfold E P at *
    tauto
  let g := fun b => if E (low f hr a b) then low f hr a b else high f hr a b
  have inj : Injective g := by
    intro b c h
    unfold g low high at h
    split_ifs at h
    · exact inj_left hr _ ((f _).injective h)
    · exact (separate hr _ _ _ _ ((f _).injective h)).elim
    · exact (separate hr _ _ _ _ ((f _).injective h.symm)).elim
    exact inj_right hr _ ((f _).injective h)
  refine ⟨⟨g,inj⟩,fun b => ?_⟩
  change E (g b)
  have := bad b
  unfold g;split <;> tauto

end Ferrers.Stab.Compression

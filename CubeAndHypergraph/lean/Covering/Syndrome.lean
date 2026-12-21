import Covering.Vertex

/-! A syndrome takes each value once on every face with distinct free
colors. We keep the identifier of the alphabet separate from its size. -/
noncomputable section
open Finset
namespace Cube.Code
variable {n s m k a b : ℕ}

def separates (f : Fin n → Fin s) (m k : ℕ) (C : Word n k → Fin (k^m)) : Prop :=
  ∀ D : Finset (Fin n), D.card = m → Set.InjOn f ↑D →
    ∀ x y : Word n k, (∀ i, i ∉ D → x i = y i) → C x = C y → x = y

def available (f : Fin n → Fin s) (m k : ℕ) :=
  ∃ C : Word n k → Fin (k^m), separates f m k C

lemma onto {f : Fin n → Fin s} {C : Word n k → Fin (k^m)}
    (hc : separates f m k C) {D : Finset (Fin n)} (hd : D.card = m)
    (hf : Set.InjOn f ↑D) (x : Word n k) (u : Fin (k^m)) :
    ∃ y ∈ face D x, C y = u := by
  have h : Function.Bijective (fun y : ↥(face D x) => C y) := by
    rw [Fintype.bijective_iff_injective_and_card,Fintype.card_coe,Fintype.card_fin,faceCard,hd]
    refine ⟨fun y z e => Subtype.ext (hc D hd hf y z ?_ e),rfl⟩
    intro i hi
    exact (onFace.mp y.property i hi).trans (onFace.mp z.property i hi).symm
  obtain ⟨y,hy⟩ := h.surjective u
  exact ⟨_,y.property,hy⟩

lemma unit (f : Fin n → Fin s) (m : ℕ) : available f m 1 := by
  refine ⟨fun _ => ⟨0,by simp⟩,?_⟩
  intro D hd hf x y h e
  exact Subsingleton.elim _ _

lemma product {f : Fin n → Fin s} (ha : available f m a) (hb : available f m b) :
    available f m (a*b) := by
  obtain ⟨A,hA⟩ := ha
  obtain ⟨B,hB⟩ := hb
  let e : Fin (a*b) ≃ Fin a × Fin b := Fintype.equivOfCardEq (by simp)
  let g : Fin (a^m) × Fin (b^m) ≃ Fin ((a*b)^m) := Fintype.equivOfCardEq (by simp [mul_pow])
  let X := fun x : Word n (a*b) => fun i => (e (x i)).1
  let Y := fun x : Word n (a*b) => fun i => (e (x i)).2
  refine ⟨fun x => g (A (X x), B (Y x)),?_⟩
  intro D hd hf x y h eq
  have hx : A (X x) = A (X y) := congrArg Prod.fst (g.injective eq)
  have hy : B (Y x) = B (Y y) := congrArg Prod.snd (g.injective eq)
  have hx' := hA D hd hf _ _ (fun i hi => by simp only [X,h i hi]) hx
  have hy' := hB D hd hf _ _ (fun i hi => by simp only [Y,h i hi]) hy
  funext i
  exact e.injective (Prod.ext (congrFun hx' i) (congrFun hy' i))

end Cube.Code

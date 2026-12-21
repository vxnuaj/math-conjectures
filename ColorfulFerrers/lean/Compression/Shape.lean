import Extension

/-! Ampleness when all but one axis have nested slices, and a product
with one unrestricted label and a tail of ordered coordinates. -/

open Finset Function
namespace Ferrers.Stab.Compression

section Chains
variable {I : Type} [DecidableEq I] {V : I → Type}

/-- All slices perpendicular to this axis form a chain under inclusion. -/
def chain (P : Rel V) (i : I) : Prop :=
  ∀ a b : V i,
    (∀ x : Point V, P (update x i a) → P (update x i b)) ∨
    (∀ x : Point V, P (update x i b) → P (update x i a))

theorem chain_step (P : Rel V) (i j : I) (h : chain P i) (ne : i ≠ j)
    (q : Bool) (c d : V j) : chain (step q j c d P) i := by
  intro a b
  have lift (a b : V i) (g : ∀ x : Point V, P (update x i a) → P (update x i b)) :
      ∀ x : Point V, step q j c d P (update x i a) → step q j c d P (update x i b) := by
    intro x
    cases q <;> simp only [step, Bool.false_eq_true, ↓reduceIte, update_comm ne]
    · exact Or.imp (g _) (g _)
    exact And.imp (g _) (g _)
  exact Or.imp (lift a b) (lift b a) (h a b)

/-- In each square one of the two axes is nested. This condition
continues to hold after taking a union or intersection of slices. -/
theorem ample_of_chain_except (P : Rel V) (s : Finset I) (k : I)
    (h : ∀ i ∈ s, i ≠ k → chain P i) : Ample s P := by
  induction s using Finset.strongInductionOn generalizing P with
  | _ s ih =>
    refine ample_iff.mpr ⟨?_,?_⟩
    · intro i j hi hj ne a b c d x
      by_cases ik : i = k
      · have jk := ne.symm.trans_eq ik
        simp only [step, Bool.false_eq_true, ↓reduceIte, update_comm ne.symm]
        rcases h j hj jk c d with g|g <;>
          have ga := g (update x i a) <;> have gb := g (update x i b) <;> tauto
      simp only [step, Bool.false_eq_true, ↓reduceIte, update_comm ne]
      rcases h i hi ik a b with g|g <;>
        have gc := g (update x j c) <;> have gd := g (update x j d) <;> tauto
    intro q j c d hj
    apply ih _ (erase_ssubset hj)
    intro i hi ik
    exact chain_step P i j (h i (mem_erase.mp hi).2 ik) (mem_erase.mp hi).1 q c d

end Chains

abbrev Axis (m : ℕ) := Option (Option (Fin m))
abbrev Label (m n : ℕ) := Fin n × Fin (n^m)
abbrev Side (m n : ℕ) := Fin ((4*m+2)*n)
abbrev Tail (m n : ℕ) := Option (Fin m) → Side m n

def Shape (m n : ℕ) : Axis m → Type
  | none => Label m n
  | some _ => Side m n

variable {m n : ℕ}

instance shapeFintype (i : Axis m) : Fintype (Shape m n i) :=
  match i with
  | none => inferInstanceAs (Fintype (Label m n))
  | some _ => inferInstanceAs (Fintype (Side m n))

instance shapeDecidableEq (i : Axis m) : DecidableEq (Shape m n i) :=
  match i with
  | none => inferInstanceAs (DecidableEq (Label m n))
  | some _ => inferInstanceAs (DecidableEq (Side m n))

def pack (a : Label m n) (b : Tail m n) : Point (Shape m n)
  | none => a
  | some i => b i

@[simp] theorem pack_none (a : Label m n) (b : Tail m n) :
    pack a b none = a := rfl

@[simp] theorem pack_some (a : Label m n) (b : Tail m n) (i : Option (Fin m)) :
    pack a b (some i) = b i := rfl

@[simp] theorem pack_eta (x : Point (Shape m n)) :
    pack (m := m) (n := n) (x none) (fun i => x (some i)) = x := by
  funext i
  cases i <;> rfl

def pack_equiv (m n : ℕ) : Label m n × Tail m n ≃ Point (Shape m n) where
  toFun x := pack x.1 x.2
  invFun x := (x none, fun i => x (some i))
  left_inv _ := rfl
  right_inv := pack_eta

@[simp] theorem pack_equiv_apply (z : Label m n × Tail m n) :
    pack_equiv m n z = pack z.1 z.2 := rfl

@[simp] theorem update_pack (a c : Label m n) (b : Tail m n) :
    update (pack a b) none c = pack c b := by
  funext i
  cases i <;> simp

/-- No order on the first label is required. -/
theorem ample_of_tail (P : Rel (Shape m n))
    (h : ∀ (a : Label m n) (b c : Tail m n), b ≤ c → P (pack a c) → P (pack a b)) :
    Ample univ P := by
  apply ample_of_chain_except P univ none
  intro i _ hi
  cases i with
  | none => exact (hi rfl).elim
  | some j =>
    have hle (a b : Side m n) (hab : a ≤ b) (x : Point (Shape m n)) :
        P (update x (some j) b) → P (update x (some j) a) := by
      let u := update x (some j) a
      let v := update x (some j) b
      let r : Tail m n := fun i => u (some i)
      let s : Tail m n := fun i => v (some i)
      have ht : r ≤ s := by
        intro i
        by_cases ij : i = j
        · subst i
          simpa [r,s,u,v] using hab
        simp [r,s,u,v,ij]
      have hh := h (x none) _ _ ht
      have hu : x none = u none := by simp [u]
      have hv : x none = v none := by simp [v]
      rwa [show pack (x none) s = v by rw [hv]; exact pack_eta v,
           show pack (x none) r = u by rw [hu]; exact pack_eta u] at hh
    intro a b
    exact (le_total (α := Side m n) a b).symm.imp (hle b a) (hle a b)

end Ferrers.Stab.Compression

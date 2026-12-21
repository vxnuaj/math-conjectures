import Ferrers.Boxes
import Ferrers.Lines

noncomputable section
open Finset
namespace Ferrers

/-- Interpolation of the two-slice determinant between zero and unit coupling. -/
theorem chord {J : Type} (s : Finset J) (z : J → ℝ)
    (hz : ∀ j, 0 ≤ z j ∧ z j ≤ 1) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    (∏ j ∈ s, (1 - r * z j)) ≤ 1 - r * (1 - ∏ j ∈ s, (1 - z j)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [prod_insert hj, prod_insert hj]
    have le : (∏ k ∈ s, (1-z k)) ≤ 1 :=
      prod_le_one (fun k _ => sub_nonneg.mpr (hz k).2) (fun k _ => sub_le_self _ (hz k).1)
    have nn : 0 ≤ 1 - r * z j :=
      sub_nonneg.mpr (mul_le_one₀ hr' (hz j).1 (hz j).2)
    refine (mul_le_mul_of_nonneg_left ih nn).trans ?_
    linarith only [mul_nonneg (mul_nonneg hr (sub_nonneg.mpr hr'))
      (mul_nonneg (hz j).1 (sub_nonneg.mpr le))]

variable {I : Type} [DecidableEq I] {V : I → Type}

/-- Inactive coordinates do not affect membership. -/
def Supported (s : Finset I) (P : Rel V) :=
  ∀ x y, (∀ i ∈ s, x i = y i) → (P x ↔ P y)

theorem Supported.reduce {s : Finset I} {P : Rel V} (h : Supported s P)
    (q : Bool) (i : I) (a b : V i) : Supported (s.erase i) (step q i a b P) := by
  intro x y he
  have e (c : V i) : P (Function.update x i c) ↔ P (Function.update y i c) := by
    apply h
    intro j hj
    by_cases eq : j = i
    · subst j; simp
    · simpa [eq] using he j (mem_erase.mpr ⟨eq,hj⟩)
  simp only [step, e]

variable (D H : Finset I → Rel V → ℝ) (g : I → ℝ)

/-- Local, one-axis inputs. The ratio is D/H on positive line products.
The four fields cover a failed square, restrictions, and the reverse equality test. -/
structure SliceLaws : Prop where
  square : ∀ s P, Supported s P → 0 < H s P → ¬Squares s P →
    D s P / H s P ≤ 1 - ∏ i ∈ s, g i
  positive : ∀ s P, Supported s P → 0 < H s P → Squares s P →
    ∀ q i (a b : V i), i ∈ s → 0 < H (s.erase i) (step q i a b P)
  restrict : ∀ s P, Supported s P → 0 < H s P → Squares s P →
    ∀ q i (a b : V i), i ∈ s →
    D s P / H s P ≤ 1 - g i * (1 - D (s.erase i) (step q i a b P) /
      H (s.erase i) (step q i a b P))
  glue : ∀ s P, Supported s P → 0 < H s P → Squares s P →
    (∀ q i (a b : V i), i ∈ s →
      D (s.erase i) (step q i a b P) = H (s.erase i) (step q i a b P)) →
    D s P = H s P

theorem from_slices (laws : SliceLaws D H g) (hg : ∀ i, 0 < g i)
    (s : Finset I) (P : Rel V) (hs : Supported s P) (hp : 0 < H s P) :
    (Ample s P ∧ D s P = H s P) ∨
    (¬Ample s P ∧ D s P / H s P ≤ 1 - ∏ i ∈ s, g i) := by
  classical
  induction s using Finset.strongInductionOn generalizing P with
  | _ s ih =>
    by_cases sq : Squares s P
    · have recu (q : Bool) (i : I) (a b : V i) (hi : i ∈ s) :=
        ih _ (erase_ssubset hi) _ (hs.reduce q i a b) (laws.positive s P hs hp sq q i a b hi)
      by_cases good : Ample s P
      · exact Or.inl ⟨good, laws.glue s P hs hp sq fun q i a b hi =>
          ((recu q i a b hi).resolve_right fun h => h.1 (good.reduce q i a b hi)).2⟩
      right
      refine ⟨good, ?_⟩
      have bad : ¬∀ q i (a b : V i), i ∈ s → Ample (s.erase i) (step q i a b P) :=
        fun h => good (ample_iff.mpr ⟨sq,h⟩)
      push Not at bad
      obtain ⟨q,i,a,b,hi,hbad⟩ := bad
      have h := ((recu q i a b hi).resolve_left fun he => hbad he.1).2
      refine (laws.restrict s P hs hp sq q i a b hi).trans ?_
      rw [← prod_erase_mul s g hi]
      linarith only [mul_le_mul_of_nonneg_left h (hg i).le]
    · exact Or.inr ⟨fun h => sq h.squares, laws.square s P hs hp sq⟩
end Ferrers

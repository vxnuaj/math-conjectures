import Extension.Frequency
open Finset Matrix Function
open scoped Classical
noncomputable section
namespace Ferrers.Stab

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

theorem extend_det (G : Matrix X X ℝ) (B S : Finset X) (f : Y → X) (inj : Injective f)
    (out : ∀ y, f y ∉ B) (hs : ∀ x, x ∈ S ↔ x ∈ B ∨ ∃ y, f y = x)
    (L R : Y → X → ℝ)
    (supp : ∀ a x, L a x ≠ 0 → x ∈ B ∨ x = f a)
    (diag : ∀ a, L a (f a) = 1)
    (act : ∀ a z, ∑ x, L a x * G x z = R a z)
    (nul : ∀ a, ∀ x ∈ B, R a x = 0) :
    (cut G S).det = (cut G B).det * (Matrix.of fun i j => R i (f j)).det := by
  let g : B ⊕ Y → S := Sum.elim (fun x => ⟨x.val,(hs _).mpr (.inl x.property)⟩)
    (fun y => ⟨f y,(hs _).mpr (.inr ⟨y,rfl⟩)⟩)
  have bij : Bijective g := by
    constructor
    · rintro (a|a) (b|b) h
      · exact congrArg Sum.inl (Subtype.ext (congrArg (fun x : S => x.val) h))
      · have e : a.val = f b := congrArg Subtype.val h
        exact (out b (e ▸ a.property)).elim
      · have e : f a = b.val := congrArg Subtype.val h
        exact (out a (e.symm ▸ b.property)).elim
      exact congrArg Sum.inr (inj (congrArg Subtype.val h))
    rintro ⟨x,h⟩
    rcases (hs x).mp h with b | ⟨y,rfl⟩
    · exact ⟨Sum.inl ⟨x,b⟩,rfl⟩
    exact ⟨Sum.inr y,rfl⟩
  let e := Equiv.ofBijective g bij
  let M := Matrix.of fun a (b : B) => L a b.val
  let U := G.submatrix (fun b : B => b.val) f
  let V := G.submatrix f (fun b : B => b.val)
  let W := G.submatrix f f
  have eq : (cut G S).submatrix e e = fromBlocks (cut G B) U V W := by
    ext (i|i) (j|j) <;> rfl
  have dot (a : Y) (z : X) :
      (∑ b : B, L a b.val * G b.val z) + G (f a) z = R a z := by
    rw [← act,← Finset.sum_subtype B (fun _ => Iff.rfl) (fun x => L a x * G x z)]
    rw [← Fintype.sum_subset (s := insert (f a) B) (f := fun x => L a x * G x z) (by
      intro x hx
      exact mem_insert.mpr (supp _ _ (left_ne_zero_of_mul hx)).symm)]
    rw [sum_insert (out a),diag,one_mul,add_comm]
  have z : M * cut G B + V = 0 := by
    ext a b
    exact (dot a b.val).trans (nul a b.val b.property)
  have d : M * U + W = Matrix.of fun i j => R i (f j) := by
    ext a b
    exact dot a (f b)
  rw [← det_submatrix_equiv_self e,eq,← one_mul (det _),
    ← show (fromBlocks 1 0 M 1).det = 1 by rw [det_fromBlocks_zero₁₂,det_one,det_one,mul_one],
    ← det_mul,fromBlocks_multiply,Matrix.one_mul,Matrix.zero_mul,add_zero,Matrix.one_mul,
    Matrix.zero_mul,add_zero,Matrix.one_mul,Matrix.one_mul,z,d,det_fromBlocks_zero₂₁]
end Ferrers.Stab

import Bipartite.Laplacian

/-! Eliminate repeated rows after factoring out the degree diagonal.
    The remaining determinant has the size of the original graph. -/

noncomputable section
open Finset Matrix Sum
namespace Ferrers.Bipartite

theorem eliminate_twins {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (f : W → V) (C : Matrix V V ℝ) (h z : V → ℝ)
    (hh : ∀ v, h v ≠ 0)
    (hz : ∀ v, (∑ j, if f j = v then (1 : ℝ) else 0) = z v) :
    (∏ v, h v) * (diagonal (h ∘ f) - C.submatrix f f).det =
      (∏ j, h (f j)) * (diagonal h - C * diagonal z).det := by
  let X : Matrix W V ℝ := Matrix.of fun j v => if f j = v then 1 else 0
  let Y : Matrix V W ℝ := Matrix.of fun v j => C v (f j) / h v
  have hXY (i j : W) : (X * Y) i j = C (f i) (f j) / h (f i) := by
    simp [X, Y, Matrix.mul_apply, ite_mul]
  have hYX (v w : V) : (Y * X) v w = C v w / h v * z w := by
    rw [Matrix.mul_apply, ← hz w, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    by_cases hf : f j = w <;> simp [X,Y,hf]
  have hL : diagonal (h ∘ f) - C.submatrix f f = diagonal (h ∘ f) * (1 - X * Y) := by
    rw [Matrix.mul_sub,Matrix.mul_one]
    congr 1
    ext i j
    rw [diagonal_mul, hXY, submatrix_apply,Function.comp_apply, mul_div_cancel₀ _ (hh _)]
  have hR : diagonal h - C * diagonal z = diagonal h * (1 - Y * X) := by
    rw [Matrix.mul_sub,Matrix.mul_one]
    congr 1
    ext i j
    rw [diagonal_mul, hYX, mul_diagonal, ← mul_assoc, mul_div_cancel₀ _ (hh _)]
  rw [hL,hR,det_mul,det_mul,det_one_sub_mul_comm,det_diagonal,det_diagonal]
  simp only [Function.comp_apply]
  ring

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

theorem update_col_cofactor (M : Matrix (A ⊕ B) (A ⊕ B) ℝ) (r : A ⊕ B) :
    (M.updateCol r (Pi.single r 1)).det = cofactor r M := by
  let S := {v : A ⊕ B // v = r}
  letI : Unique S := ⟨⟨⟨r,rfl⟩⟩, fun i => Subtype.ext i.property⟩
  let p : Others r → A ⊕ B := Subtype.val
  let e : S ⊕ Others r ≃ A ⊕ B := Equiv.sumCompl (fun i => i = r)
  let N := M.updateCol r (Pi.single r 1)
  let K : Matrix S S ℝ := Matrix.of fun _ _ => 1
  let L : Matrix S (Others r) ℝ := Matrix.of fun _ i => M r i.val
  have h : N.submatrix e e = fromBlocks K L 0 (M.submatrix p p) := by
    ext (u|v) (i|j)
    · change N u.val i.val = 1
      simp [N,u.property,i.property]
    · change N u.val j.val = M r j.val
      simp [N,u.property,updateCol_ne j.property]
    · change N v.val i.val = 0
      simp [N,i.property,v.property]
    · exact updateCol_ne j.property
  rw [← det_submatrix_equiv_self e, h, det_fromBlocks_zero₂₁, det_unique]
  exact one_mul _

theorem adjusted_det (C : Matrix (A ⊕ B) (A ⊕ B) ℝ) (h z : A ⊕ B → ℝ) (r : A ⊕ B)
    (hM : (diagonal h - C * diagonal z).det = 0) :
    z r * (diagonal h - C * diagonal (fun i => z i - if r = i then 1 else 0)).det =
      h r * cofactor r (diagonal h - C * diagonal z) := by
  let M := diagonal h - C * diagonal z
  let N := diagonal h - C * diagonal (fun i => z i - if r = i then 1 else 0)
  have e : N = M.updateCol r (fun i => N i r) := by
    ext i j
    by_cases hj : j = r
    · rw [hj,updateCol_self]
    · simp [N,M,updateCol_ne hj, Ne.symm hj]
  have hc : z r • (fun i => N i r) =
      (z r - 1) • (fun i => M i r) + h r • Pi.single r 1 := by
    funext i
    by_cases hi : i = r <;>
      simp [M,N,diagonal_apply,hi] <;> ring
  change z r * N.det = h r * cofactor r M
  rw [e, ← det_updateCol_smul, hc, det_updateCol_add, det_updateCol_smul,
    det_updateCol_smul, updateCol_eq_self, update_col_cofactor, show M.det = 0 from hM,
    mul_zero,zero_add]

end Ferrers.Bipartite

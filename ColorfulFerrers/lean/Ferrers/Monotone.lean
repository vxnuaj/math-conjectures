import Ferrers.Erase
open Finset Matrix
noncomputable section
namespace Ferrers
variable {J X : Type} [Fintype J] [LinearOrder J] [Fintype X] [DecidableEq X]
 (G : Matrix X X ℝ) (hg : G.PosSemidef) (S : J → Finset X)

include hg
omit [Fintype X] [DecidableEq X] in
theorem stack_psd (p : J → ℝ) (hp : ∀ j, 0 ≤ p j) (ht : ∑ j, p j ≤ 1) :
    (stack p S G).PosSemidef := by
  let u := fun j => Real.sqrt (p j)
  have h : ∑ j, u j ^ 2 ≤ 1 := by simp only [u,Real.sq_sqrt (hp _)]; exact ht
  have e : Matrix.of (axis p) = 1 - vecMulVec u u := by
    ext a b
    simp [axis,u,one_apply,vecMulVec_apply]
  have h' : (Matrix.of (axis p)).PosSemidef := e.symm ▸ rankOnePSD u h
  exact (h'.submatrix (fun a : Rows S => a.1)).hadamard
    (hg.submatrix (fun a : Rows S => a.2.val))

theorem bump_bound (p : J → ℝ) (j : J) (r : ℝ) (hr : 0 < r)
    (hp : ∀ j, 0 ≤ p j)
    (ht : ∑ a, bump p j r a ≤ 1)
    (hb : ∀ i, load S (bump p j r) i < 1) :
    (stack (bump p j r) S G).det / vert S (bump p j r) ≤
    (stack p S G).det / vert S p := by
  have inc (a) : p a ≤ bump p j r a := le_add_of_nonneg_right (by split <;> linarith)
  by_cases z : (stack (bump p j r) S G).det = 0
  · rw [z,zero_div]
    apply div_nonneg (stack_psd G hg S p hp ((sum_le_sum fun a _ => inc a).trans ht)).det_nonneg
    refine (vert_pos S p fun i => lt_of_le_of_lt (sum_le_sum fun a _ => ?_) (hb i)).le
    split <;> [exact inc _; exact le_rfl]
  have pd := (stack_psd G hg S _ (fun a => (hp a).trans (inc a)) ht).posDef_iff_det_ne_zero.mpr z
  let n := Fintype.card X
  let e := (Fintype.equivFin X).symm
  let key := fun x => if x ∈ S j then -load S p x else (1:ℝ)
  let a := fun i => key (e i)
  let f := (Tuple.sort a).trans e
  let T : J → Finset (Fin n) := fun j => univ.filter fun i => f i ∈ S j
  have mem (i j) : i ∈ T j ↔ f i ∈ S j := by simp [T]
  let g (j : J) : T j ≃ S j :=
    { toFun := fun i => ⟨f i.val,(mem _ _).mp i.property⟩
      invFun := fun x => ⟨f.symm x.val,(mem _ _).mpr (by simp)⟩
      left_inv := fun _ => Subtype.ext (f.symm_apply_apply _)
      right_inv := fun _ => Subtype.ext (f.apply_symm_apply _) }
  let k : Rows T ≃ Rows S := Equiv.sigmaCongrRight g
  have eq (q : J → ℝ) : stack q T (G.submatrix f f) = (stack q S G).submatrix k k := rfl
  have el (q : J → ℝ) (i) : load T q i = load S q (f i) := by simp only [load,mem]
  have ev (q : J → ℝ) : vert T q = vert S q :=
    Fintype.prod_equiv f _ _ fun i => by rw [el]
  have mono : Monotone (key ∘ f) := Tuple.monotone_sort a
  have init : Initial (T j) := by
    intro i hi l hli
    have h := mono hli
    rw [mem] at hi ⊢
    by_contra bad
    simp only [Function.comp_apply,key,if_neg bad,if_pos hi] at h
    have nonneg : 0 ≤ load S p (f i) := sum_nonneg fun m _ => by split <;> [exact hp _;exact le_rfl]
    linarith
  have ord : ∀ i ∈ T j, ∀ l ∈ T j, i ≤ l → load T p l ≤ load T p i := by
    intro i hi l hl hil
    rw [el,el]
    simpa only [Function.comp_apply,key,if_pos ((mem _ _).mp hi),
      if_pos ((mem _ _).mp hl),neg_le_neg_iff] using mono hil
  have res := ordered_bump T p j r hr _ (hg.submatrix f) init ord hp ht
    (fun i => by rw [el]; exact hb _) (by rw [eq];exact pd.submatrix k.injective)
  simpa only [eq,ev,det_submatrix_equiv_self] using res
end Ferrers

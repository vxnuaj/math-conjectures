import Ferrers.Projection
open Matrix Finset
noncomputable section
namespace Ferrers

variable {J : Type} [Fintype J] [LinearOrder J] {T : J → Type}
  [∀ j, Fintype (T j)] [∀ j, DecidableEq (T j)]

theorem det_blocks (A : ∀ j, Matrix (T j) (T j) ℝ) :
    (blockDiagonal' A).det = ∏ j, (A j).det := by
  rw [(blockTriangular_blockDiagonal' A).det]
  refine (prod_congr (s₂ := univ.image (Sigma.fst (β := T)))
    (g := fun j => (A j).det) rfl ?_).trans (prod_subset (subset_univ _) ?_)
  · intro j _
    let e : T j ≃ {x : Sigma T // x.fst = j} :=
      { toFun := fun k => ⟨⟨j,k⟩,rfl⟩
        invFun := fun x => x.property ▸ x.val.snd
        left_inv := by intro k; rfl
        right_inv := by rintro ⟨⟨a,b⟩,h⟩; change a = j at h; subst a; rfl }
    rw [← det_submatrix_equiv_self e]
    congr 1
    ext a b
    exact blockDiagonal'_apply_eq A j a b
  · intro j _ hj
    letI : IsEmpty (T j) := ⟨fun k => hj (mem_image.mpr ⟨⟨j,k⟩,mem_univ _,rfl⟩)⟩
    exact det_isEmpty

variable {X : Type} [Fintype X] [DecidableEq X]
def catCols (V : ∀ j, Matrix X (T j) ℝ) : Matrix X (Sigma T) ℝ :=
  Matrix.of fun i a => V a.1 i a.2

omit [∀ j, DecidableEq (T j)] [Fintype X] [DecidableEq X] in
theorem cat_mul (V : ∀ j, Matrix X (T j) ℝ) (A : ∀ j, Matrix (T j) (T j) ℝ) :
    catCols V * blockDiagonal' A = catCols (fun j => V j * A j) := by
  ext i ⟨j,k⟩
  rw [Matrix.mul_apply, Fintype.sum_sigma, sum_eq_single j]
  · simp [catCols, Matrix.mul_apply]
  · intro l _ ne
    exact sum_eq_zero fun a _ => by rw [blockDiagonal'_apply_ne A a k ne, mul_zero]
  · simp

def pack (p : J → ℝ) (V : ∀ j, Matrix X (T j) ℝ) :=
  catCols fun j => Real.sqrt (p j) • V j

def sliced (p : J → ℝ) (V : ∀ j, Matrix X (T j) ℝ) :=
  blockDiagonal' (fun j => (V j)ᴴ * V j) - (pack p V)ᴴ * pack p V

theorem split_det (p : J → ℝ) (hp : ∀ j, 0 ≤ p j) (V : ∀ j, Matrix X (T j) ℝ)
    (hv : ∀ j, ((V j)ᴴ * V j).PosDef) :
    (sliced p V).det =
    (∏ j, ((V j)ᴴ * V j).det) * (1 - ∑ j, p j • proj (V j)).det := by
  let G := fun j => (V j)ᴴ * V j
  let B := blockDiagonal' G
  let D := blockDiagonal' (fun j => (G j)⁻¹)
  let C := pack p V
  have inv : B * D = 1 := by
    unfold B D
    rw [← blockDiagonal'_mul]
    have eq : (fun j => G j * (G j)⁻¹) = 1 := funext fun j =>
      mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hv j).det_pos.ne')
    rw [eq, blockDiagonal'_one]
  have fac : sliced p V = B * (1 - D * Cᴴ * C) := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc, inv, Matrix.one_mul]
    rfl
  have eq : C * D * Cᴴ = ∑ j, p j • proj (V j) := by
    unfold C D pack
    rw [cat_mul]
    ext a b
    rw [Matrix.mul_apply, Fintype.sum_sigma, Matrix.sum_apply]
    apply sum_congr rfl
    intro j _
    simp only [catCols, of_apply, conjTranspose_apply, Matrix.smul_apply,
      smul_eq_mul, star_trivial, proj, G, Matrix.mul_apply, mul_sum]
    apply sum_congr rfl
    intro k _
    simp_rw [mul_assoc (Real.sqrt (p j)) (V j a _), ← mul_sum]
    linear_combination ((∑ x, V j a x * ((V j)ᴴ * V j)⁻¹ x k) * V j b k) *
      Real.sq_sqrt (hp j)
  rw [fac, det_mul, det_one_sub_mul_comm, ← Matrix.mul_assoc, eq, det_blocks]

omit [LinearOrder J] in
theorem avg_psd (Q : J → Matrix X X ℝ) (hq : ∀ j, Projection (Q j))
    (p : J → ℝ) (hp : ∀ j, 0 ≤ p j) (ht : ∑ j, p j ≤ 1) :
    (1 - ∑ j, p j • Q j).PosSemidef := by
  have aux (s : Finset J) : (∑ j ∈ s, p j • (1 - Q j)).PosSemidef := by
    classical
    induction s using Finset.induction_on with
    | empty => simp only [sum_empty]; exact .zero
    | @insert j s h ih =>
      have he : Projection (1 - Q j) := by
        refine ⟨(PosSemidef.one.isHermitian).sub (hq j).symm, ?_⟩
        rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, (hq j).square, sub_self, sub_zero]
      rw [sum_insert h]
      exact (he.psd.smul (hp j)).add ih
  have res := (PosSemidef.one (n := X) (R := ℝ)).smul (sub_nonneg.mpr ht) |>.add (aux univ)
  simp only [smul_sub, sum_sub_distrib, ← sum_smul, sub_smul, one_smul] at res
  rwa [sub_add_sub_cancel] at res

theorem split_bound {n : ℕ} (S : J → Finset (Fin n))
    (p : J → ℝ) (hp : ∀ j, 0 ≤ p j) (ht : ∑ j, p j ≤ 1)
    (V : (j : J) → Matrix (Fin n) (S j) ℝ)
    (hv : ∀ j, ((V j)ᴴ * V j).PosDef)
    (tri : ∀ j i (x : S j), x.val < i → V j i x = 0)
    (ord : Antitone (fun i => ∑ j, if i ∈ S j then p j else 0))
    (hb : ∀ i, (∑ j, if i ∈ S j then p j else 0) ≤ 1) :
    (sliced p V).det ≤ (∏ j, ((V j)ᴴ * V j).det) *
      ∏ i, (1 - ∑ j, if i ∈ S j then p j else 0) := by
  have hq := fun j => (proj_spec (V j) (hv j)).1
  rw [split_det p hp V hv]
  apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun j _ => (hv j).det_pos.le)
  let M := ∑ j, p j • proj (V j)
  let b := fun i => ∑ j, if i ∈ S j then p j else 0
  have ps : (1 - M).PosSemidef := avg_psd _ hq p hp ht
  have dom : Dominates (fun i => M i i) b := by
    simp only [M, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact flag_dominates _ p hp S hq V hv (fun j => proj_maps _ (hv j)) tri
  by_cases he : (1 - M).det = 0
  · exact he.le.trans (prod_nonneg fun i _ => sub_nonneg.mpr (hb i))
  apply flag_bound M ps b ord _ dom
  intro i
  let k : Fin n := ⟨0, Nat.zero_le i.val |>.trans_lt i.isLt⟩
  have first (j : Fin n) : k ≤ j := Nat.zero_le _
  have h := dom (fun j => if j = k then 1 else 0) (by
    intro l j h
    by_cases e : j = k
    · subst j; rw [le_antisymm h (first l)]
    · simp [e]; split <;> norm_num) (by intro j; split <;> norm_num)
  simp only [ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, if_true] at h
  have hx := (ps.posDef_iff_det_ne_zero.mpr he).diag_pos (i := k)
  rw [Matrix.sub_apply, one_apply_eq] at hx
  exact (ord (first i)).trans_lt ((sub_nonneg.mp h).trans_lt (sub_pos.mp hx))
end Ferrers

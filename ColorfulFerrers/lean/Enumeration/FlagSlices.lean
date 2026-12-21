import Enumeration.Flag

/-!
# The flag comparison in arbitrary Gram coordinates

A different realization of the Gram vectors can be used to prove both
parts of the flag comparison. The determinant and the second moment
are unchanged, including when the joint Gram matrix is singular.
-/

open Matrix Finset
noncomputable section
namespace Ferrers.Enumeration

variable {J X Y : Type} [Fintype J] [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  {T : J → Type} [∀ j, Fintype (T j)] [∀ j, DecidableEq (T j)]
  (V : ∀ j, Matrix X (T j) ℝ) (U : ∀ j, Matrix Y (T j) ℝ)
  (eq : ∀ j k, (V j)ᴴ * V k = (U j)ᴴ * U k)

omit [DecidableEq X] [DecidableEq Y] [Fintype J] in
include eq in
theorem projection_pair_gram (j k : J) :
    (proj (V j) * proj (V k)).trace = (proj (U j) * proj (U k)).trace := by
  have iden {Z : Type} [Fintype Z] (M : ∀ i, Matrix Z (T i) ℝ) :
      (proj (M j) * proj (M k)).trace =
        (((M k)ᴴ * M j) * ((M j)ᴴ * M j)⁻¹ *
          ((M j)ᴴ * M k) * ((M k)ᴴ * M k)⁻¹).trace := by
    unfold proj
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [iden V, iden U, eq, eq, eq, eq]

omit [DecidableEq X] [DecidableEq Y] in
include eq in
theorem projection_square_gram (p : J → ℝ) :
    let A := mix (fun j => proj (V j)) p
    let B := mix (fun j => proj (U j)) p
    (A * A).trace = (B * B).trace := by
  simp only [mix, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
    trace_sum, trace_smul, projection_pair_gram V U eq]

variable [LinearOrder J]

omit [DecidableEq X] [DecidableEq Y] [Fintype J] [∀ j, Fintype (T j)] [∀ j, DecidableEq (T j)] in
include eq in
theorem sliced_gram (p : J → ℝ) : sliced p V = sliced p U := by
  have ee {Z : Type} [Fintype Z] (M : ∀ i, Matrix Z (T i) ℝ) (j k : J) (a : T j) (b : T k) :
      ((pack p M)ᴴ * pack p M) ⟨j,a⟩ ⟨k,b⟩ =
        Real.sqrt (p j) * Real.sqrt (p k) * ((M j)ᴴ * M k) a b := by
    simp only [Matrix.mul_apply, conjTranspose_apply, star_trivial, pack, catCols, of_apply,
      Matrix.smul_apply, smul_eq_mul, mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  unfold sliced
  simp only [eq]
  congr 1
  ext ⟨j,a⟩ ⟨k,b⟩
  rw [ee, ee, eq]

include eq in
theorem projection_det_gram (p : J → ℝ) (hp : ∀ j, 0 ≤ p j)
    (hv : ∀ j, ((V j)ᴴ * V j).PosDef) :
    (1 - mix (fun j => proj (V j)) p).det = (1 - mix (fun j => proj (U j)) p).det := by
  have hu (j) : ((U j)ᴴ * U j).PosDef := by rw [← eq]; exact hv j
  have e := congrArg Matrix.det (sliced_gram V U eq p)
  rw [split_det p hp V hv, split_det p hp U hu] at e
  simp only [eq] at e
  exact mul_left_cancel₀ (prod_pos (s := univ) fun j _ => (hu j).det_pos).ne' e

omit [LinearOrder J] in
/-- Lemma 3.1, for arbitrary Gram vectors, with all equality cases. -/
theorem flag_slices (W : Matrix X X ℝ) (S : J → Finset X)
    (fr : ∀ j, Free W (S j)) (p : J → ℝ) (hp : ∀ j, 0 ≤ p j)
    (hs : ∑ j, p j ≤ 1) (hl : ∀ x, load S p x < 1) :
    let M := mix (fun j => spanP W (S j)) p
    (1 - M).det ≤ vert S p ∧
      ((1 - M).det = vert S p ↔ (M * M).trace = ∑ x, (load S p x)^2) := by
  letI : LinearOrder J := LinearOrder.lift' (Fintype.equivFin J) (Fintype.equivFin J).injective
  let n := Fintype.card X
  let e := (Fintype.equivFin X).symm
  let a : Fin n → ℝ := fun i => -load S p (e i)
  let f := (Tuple.sort a).trans e
  let b : Fin n → ℝ := fun i => load S p (f i)
  have ord : Antitone b := fun _ _ h => neg_le_neg_iff.mp (Tuple.monotone_sort a h)
  have hb (i) : 0 ≤ b i ∧ b i < 1 :=
    ⟨sum_nonneg fun j _ => by split <;> [exact hp _; exact le_rfl], hl _⟩
  obtain ⟨Z, hz, tri⟩ := triangular _
    ((posSemidef_conjTranspose_mul_self W).submatrix f)
  let C (j : J) := cols W (S j)
  let U (j : J) := Z.submatrix id (fun x : S j => f.symm x.val)
  have gram (j k) : (C j)ᴴ * C k = (U j)ᴴ * U k := by
    ext x y
    change (Wᴴ * W) x.val y.val = (Zᴴ * Z) (f.symm x.val) (f.symm y.val)
    rw [hz, submatrix_apply, f.apply_symm_apply, f.apply_symm_apply]
  let Q (j) := proj (U j)
  have hu (j) : ((U j)ᴴ * U j).PosDef := by rw [← gram]; exact fr j
  have hq (j) : Projection (Q j) := (proj_spec _ (hu j)).1
  let T : J → Finset (Fin n) := fun j => univ.filter fun i => f i ∈ S j
  have mem (j i) : i ∈ T j ↔ f i ∈ S j := by simp [T]
  let g (j : J) : T j → S j := fun i => ⟨f i.val, (mem j _).mp i.property⟩
  let A (j) := (U j).submatrix id (g j)
  have ha (j) : ((A j)ᴴ * A j).PosDef := by
    have inj : Function.Injective (g j) :=
      fun _ _ h => Subtype.ext (f.injective (congrArg Subtype.val h))
    exact (hu j).submatrix inj
  have fix (j) : Q j * A j = A j :=
    congrArg (fun R : Matrix (Fin n) (S j) ℝ => R.submatrix id (g j)) (proj_maps _ (hu j))
  have tr (j i) (x : T j) (h : x.val < i) : A j i x = 0 := by
    change Z i (f.symm (f x.val)) = 0
    rw [f.symm_apply_apply]
    exact tri _ _ h
  have dom : Dominates (fun i => mix Q p i i) b := by
    have d := flag_dominates Q p hp T hq A ha fix tr
    simp only [mem] at d
    simp only [mix, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact d
  have result := flag_sharp (mix Q p) (avg_psd Q hq p hp hs) b ord hb dom
  have ed := projection_det_gram C U gram p hp fr
  have et := projection_square_gram C U gram p
  have ev : (∏ i, (1 - b i)) = vert S p := f.prod_comp fun x => 1 - load S p x
  have es : (∑ i, b i ^ 2) = ∑ x, load S p x ^ 2 := f.sum_comp fun x => load S p x ^ 2
  rw [ev, es] at result
  dsimp only
  unfold spanP
  rw [ed, et]
  exact result

end Ferrers.Enumeration

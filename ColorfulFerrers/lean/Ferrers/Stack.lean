import Ferrers.Factor
open Matrix Finset
noncomputable section
namespace Ferrers

variable {J : Type} [Fintype J] [LinearOrder J] {X : Type}
  [Fintype X] [DecidableEq X]
def axis (p : J → ℝ) (a b : J) :=
  (if a = b then 1 else 0) - Real.sqrt (p a) * Real.sqrt (p b)

abbrev Rows (S : J → Finset X) := (j : J) × (S j)
def stack (p : J → ℝ) (S : J → Finset X) (G : Matrix X X ℝ) :
    Matrix (Rows S) (Rows S) ℝ :=
  Matrix.of fun a b => axis p a.1 b.1 * G a.2.val b.2.val

def cut (G : Matrix X X ℝ) (s : Finset X) :=
  G.submatrix (fun x : s => x.val) (fun x : s => x.val)

theorem stack_bound_sorted {n : ℕ} (S : J → Finset (Fin n))
    (p : J → ℝ) (hp : ∀ j, 0 ≤ p j) (ht : ∑ j, p j ≤ 1)
    (G : Matrix (Fin n) (Fin n) ℝ) (hg : G.PosSemidef)
    (ord : Antitone (fun i => ∑ j, if i ∈ S j then p j else 0))
    (hs : (stack p S G).PosSemidef) :
    (stack p S G).det ≤ (∏ j, (cut G (S j)).det) *
      ∏ i, (1 - ∑ j, if i ∈ S j then p j else 0) := by
  have hb (i : Fin n) : (∑ j, if i ∈ S j then p j else 0) ≤ 1 := by
    apply le_trans _ ht
    exact sum_le_sum fun j _ => by split <;> [exact le_rfl;exact hp j]
  by_cases zero : (stack p S G).det = 0
  · rw [zero]
    exact mul_nonneg (prod_nonneg fun j _ => (hg.submatrix _).det_nonneg)
      (prod_nonneg fun i _ => sub_nonneg.mpr (hb i))
  obtain ⟨W,hW,htri⟩ := triangular G hg
  let V := fun j => W.submatrix id (fun a : S j => a.val)
  have hv (j) : (V j)ᴴ * V j = cut G (S j) := by rw [← hW]; rfl
  have eq : sliced p V = stack p S G := by
    ext ⟨j,a⟩ ⟨k,b⟩
    have mul : ((pack p V)ᴴ * pack p V) ⟨j,a⟩ ⟨k,b⟩ =
        Real.sqrt (p j) * Real.sqrt (p k) * G a.val b.val := by
      rw [← hW]
      simp only [Matrix.mul_apply, conjTranspose_apply, star_trivial, pack, catCols, of_apply,
        Matrix.smul_apply, smul_eq_mul,V,submatrix_apply,id_eq,mul_sum]
      apply sum_congr rfl
      intros
      ring
    rw [sliced, Matrix.sub_apply, mul]
    by_cases h : j = k
    · subst k
      rw [blockDiagonal'_apply_eq,hv]
      simp [stack,axis,cut,sub_mul]
    · rw [blockDiagonal'_apply_ne (fun l => (V l)ᴴ * V l) a b h]
      simp [stack,axis,h]
  have hpd := hs.posDef_iff_det_ne_zero.mpr zero
  rw [← eq, sliced] at hpd
  have hd := hpd.add_posSemidef (posSemidef_conjTranspose_mul_self (pack p V))
  rw [sub_add_cancel] at hd
  have pos (j) : ((V j)ᴴ * V j).PosDef := by
    let f := fun x : S j => (⟨j,x⟩ : Rows S)
    have inj : Function.Injective f := by intro x y h; simpa [f] using h
    have hm := hd.submatrix inj
    apply Eq.mp _ hm
    congr 1
    ext a b
    exact blockDiagonal'_apply_eq (fun l => (V l)ᴴ * V l) j a b
  have res := split_bound S p hp ht V pos (fun _ _ _ h => htri _ _ h) ord hb
  simp_rw [eq,hv] at res
  exact res

theorem stack_bound (S : J → Finset X)
    (p : J → ℝ) (hp : ∀ j, 0 ≤ p j) (ht : ∑ j, p j ≤ 1)
    (G : Matrix X X ℝ) (hg : G.PosSemidef)
    (hs : (stack p S G).PosSemidef) :
    (stack p S G).det ≤ (∏ j, (cut G (S j)).det) *
      ∏ i, (1 - ∑ j, if i ∈ S j then p j else 0) := by
  let n := Fintype.card X
  let e := (Fintype.equivFin X).symm
  let b := fun i => ∑ j, if i ∈ S j then p j else 0
  let a : Fin n → ℝ := fun i => - b (e i)
  let f := (Tuple.sort a).trans e
  let T : J → Finset (Fin n) := fun j => univ.filter fun i => f i ∈ S j
  have mem (i j) : i ∈ T j ↔ f i ∈ S j := by simp [T]
  let g (j : J) : T j ≃ S j :=
    { toFun := fun i => ⟨f i.val,(mem _ _).mp i.property⟩
      invFun := fun x => ⟨f.symm x.val,(mem _ _).mpr (by simp)⟩
      left_inv := fun _ => Subtype.ext (f.symm_apply_apply _)
      right_inv := fun _ => Subtype.ext (f.apply_symm_apply _) }
  let k : Rows T ≃ Rows S := Equiv.sigmaCongrRight g
  have eq : stack p T (G.submatrix f f) = (stack p S G).submatrix k k := rfl
  have ord : Antitone (fun i => ∑ j, if i ∈ T j then p j else 0) := by
    intro u v h
    simp only [mem]
    exact neg_le_neg_iff.mp (Tuple.monotone_sort a h)
  have res := stack_bound_sorted T p hp ht _ (hg.submatrix f) ord
    (show (stack p T (G.submatrix f f)).PosSemidef from hs.submatrix k)
  rw [eq, det_submatrix_equiv_self] at res
  apply res.trans_eq
  congr 1
  · exact prod_congr rfl fun j _ => det_submatrix_equiv_self (g j) (cut G (S j))
  · exact Fintype.prod_equiv f _ _ fun i => by simp only [mem]
end Ferrers

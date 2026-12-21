import Weighted

noncomputable section
open Finset Matrix
open scoped Matrix
namespace Mass

variable {r n : ℕ}

section Rectangular

variable {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix (Fin r) ι ℝ)
    (N : Matrix ι (Fin r) ℝ)

def term (f : Fin r → ι) := (M.submatrix id f).det * ∏ i, N (f i) i

omit [DecidableEq ι] in
theorem expandDet :
    (M * N).det = ∑ f : Fin r → ι, term M N f := by
  simp only [term, det_apply', mul_apply, prod_univ_sum, mul_sum,
    Fintype.piFinset_univ, submatrix_apply, id_eq, prod_mul_distrib,
    sum_mul, _root_.mul_assoc]
  rw [sum_comm]

omit [Fintype ι] [DecidableEq ι] in
theorem noRepeat {f : Fin r → ι} (hf : ¬Function.Injective f) :
    term M N f = 0 := by
  obtain ⟨i,j,e,h⟩ := Function.not_injective_iff.mp hf
  rw [term, det_zero_of_column_eq h (by simp [e]), zero_mul]

theorem detPartition :
    (M*N).det = ∑ s ∈ powersetCard r (univ : Finset ι),
      ∑ f : Fin r → ι with univ.image f ⊆ s, term M N f := by
  rw [expandDet]
  simp only [sum_filter]
  rw [sum_comm (s := powersetCard r (univ : Finset ι))]
  apply sum_congr rfl
  intro f _
  by_cases h : Function.Injective f
  · have hr : (univ.image f).card = r := by rw [card_image_of_injective _ h, card_univ,Fintype.card_fin]
    have mem : univ.image f ∈ powersetCard r (univ : Finset ι) :=
      mem_powersetCard.mpr ⟨subset_univ _,hr⟩
    rw [sum_eq_single_of_mem _ mem, if_pos (Subset.refl _)]
    intro s hs he
    rw [if_neg]
    exact fun hsub => he (eq_of_subset_of_card_le hsub
      ((mem_powersetCard.mp hs).2.le.trans hr.ge)).symm
  · simp [noRepeat M N h]

theorem minorSum (s : Finset ι) (g : Fin r → ι) (gin : Function.Injective g)
    (ge : univ.image g = s) :
    ∑ f : Fin r → ι with univ.image f ⊆ s, term M N f =
      (M.submatrix id g).det * (N.submatrix g id).det := by
  rw [← det_mul, expandDet]
  symm
  apply sum_bij (fun h _ => g ∘ h)
  · intro h _
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    intro a ha
    obtain ⟨k,_,rfl⟩ := mem_image.mp ha
    rw [← ge]
    exact mem_image_of_mem g (mem_univ _)
  · intro h _ k _ e
    exact funext fun i => gin (congrFun e i)
  · intro f hf
    have pre (i : Fin r) : ∃ j, g j = f i := by
      have h := (mem_filter.mp hf).2 (mem_image_of_mem f (mem_univ i))
      rw [← ge] at h
      obtain ⟨j,_,e⟩ := mem_image.mp h
      exact ⟨j,e⟩
    choose h hh using pre
    exact ⟨h,mem_univ _,funext hh⟩
  · intros; rfl

end Rectangular

def bases (A : Mat r n) := (powersetCard r (univ : Finset (Fin n))).filter
    (fun s => ∃ f : Fin r → Fin n, univ.image f = s ∧ (A.submatrix id f).det ≠ 0)

theorem castMinor (A : Mat r n) (f : Fin r → Fin n) :
    ((A.submatrix id f).det : ℝ) = ((liftA A).submatrix id f).det :=
  (Int.castRingHom ℝ).map_det _

theorem tuSquare {A : Mat r n} (tu : A.IsTotallyUnimodular)
    (f : Fin r → Fin n) (h : (A.submatrix id f).det ≠ 0) :
    ((liftA A).submatrix id f).det ^ 2 = 1 := by
  rw [← castMinor]
  obtain ⟨s,hs⟩ := (Matrix.isTotallyUnimodular_iff_fintype A).mp tu (Fin r) id f
  rw [← hs] at h ⊢
  cases s with
  | zero => exact (h rfl).elim
  | pos => norm_num [show (SignType.pos : ℤ) = 1 by rfl]
  | neg => norm_num [show (SignType.neg : ℤ) = -1 by rfl]

def gram (A : Mat r n) (v : Fin n → ℝ) :=
  liftA A * Matrix.diagonal v * (liftA A)ᵀ

theorem gramSum {A : Mat r n} (tu : A.IsTotallyUnimodular) (v : Fin n → ℝ) :
    (gram A v).det = ∑ s ∈ bases A, ∏ i ∈ s, v i := by
  classical
  rw [gram, Matrix.mul_assoc, detPartition, bases, sum_filter]
  apply sum_congr rfl
  intro s hs
  have card := (mem_powersetCard.mp hs).2
  have e (f : Fin r → Fin n) (h : univ.image f = s) :
      ∑ g : Fin r → Fin n with univ.image g ⊆ s,
        term (liftA A) (Matrix.diagonal v * (liftA A)ᵀ) g =
      ((liftA A).submatrix id f).det ^ 2 * ∏ i ∈ s, v i := by
    have inj : Set.InjOn f (↑(univ : Finset (Fin r))) := card_image_iff.mp
      (by rw [h,card,card_univ,Fintype.card_fin])
    have fi : Function.Injective f := fun _ _ => inj (mem_univ _) (mem_univ _)
    rw [minorSum _ _ s f fi h]
    have mat : (Matrix.diagonal v * (liftA A)ᵀ).submatrix f id =
        Matrix.diagonal (v ∘ f) * ((liftA A).submatrix id f)ᵀ := by
      ext i j
      simp [diagonal_mul]
    rw [mat, det_mul, det_diagonal, det_transpose, ← h, prod_image inj]
    simp only [Function.comp_apply]
    ring
  split
  · rename_i hy
    obtain ⟨f,hf,hn⟩ := hy
    rw [e f hf, tuSquare tu f hn, one_mul]
  · rename_i hy
    let f := s.orderEmbOfFin card
    have hf : univ.image f = s := s.image_orderEmbOfFin_univ card
    have z : (A.submatrix id f).det = 0 := by
      by_contra hn
      exact hy ⟨f,hf,hn⟩
    rw [e f hf, ← castMinor, z]
    norm_num


def basisProb (A : Mat r n) (v : Fin n → ℝ) (s : Finset (Fin n)) :=
  (∏ i ∈ s, v i) / (gram A v).det

def inclusion (A : Mat r n) (v : Fin n → ℝ) (i : Fin n) :=
  ∑ s ∈ bases A, if i ∈ s then basisProb A v s else 0

variable {A : Mat r n} {v : Fin n → ℝ}

theorem basisTotal (tu : A.IsTotallyUnimodular) (hd : 0 < (gram A v).det) :
    ∑ s ∈ bases A, basisProb A v s = 1 := by
  simp only [basisProb, div_eq_mul_inv, ← sum_mul]
  rw [← gramSum tu, mul_inv_cancel₀ hd.ne']

theorem sumInclusion (tu : A.IsTotallyUnimodular) (hd : 0 < (gram A v).det) :
    ∑ i, inclusion A v i = r := by
  unfold inclusion
  rw [sum_comm]
  calc
    _ = ∑ s ∈ bases A, (r:ℝ) * basisProb A v s := by
      apply sum_congr rfl
      intro s hs
      rw [← sum_filter, show (univ.filter fun i => i ∈ s) = s by ext; simp,
        sum_const, nsmul_eq_mul, (mem_powersetCard.mp (mem_filter.mp hs).1).2]
    _ = _ := by rw [← mul_sum, basisTotal tu hd, mul_one]

theorem probNonneg (hv : ∀ i, 0 ≤ v i) (hd : 0 < (gram A v).det) (s : Finset (Fin n)) :
    0 ≤ basisProb A v s := div_nonneg (prod_nonneg fun i _ => hv i) hd.le

theorem inclBounds (tu : A.IsTotallyUnimodular) (hv : ∀ i, 0 ≤ v i)
    (hd : 0 < (gram A v).det) (i : Fin n) : 0 ≤ inclusion A v i ∧ inclusion A v i ≤ 1 := by
  unfold inclusion
  constructor
  · exact sum_nonneg fun s _ => by split <;> simp [probNonneg hv hd]
  · exact le_trans (sum_le_sum (g := basisProb A v) (fun s _ => by
      split <;> simp [probNonneg hv hd])) (basisTotal tu hd).le

theorem lowStep (tu : A.IsTotallyUnimodular) (hv : ∀ i, 0 ≤ v i)
    (hd : 0 < (gram A v).det) (Q : ℝ) (hq : 0 ≤ Q)
    (M : Finset (Fin n) → ℝ)
    (integrals : ∀ s ∈ bases A, (∏ i ∈ s, v i) * M s ^ 2 ≤ ∏ i ∈ s, inclusion A v i)
    (majorant : Q ≤ ∑ s ∈ bases A, basisProb A v s * M s) :
    UpperStep r (gram A v).det Q := by
  refine .average (bases A) (inclusion A v) (basisProb A v) M hd hq
    (fun i => (inclBounds tu hv hd i).1) (sumInclusion tu hd)
    (fun s _ => probNonneg hv hd s) (basisTotal tu hd) ?_ majorant
  intro s hs
  rw [basisProb, mul_div_cancel₀ _ hd.ne']
  exact integrals s hs

def extend (A : Mat r n) : Mat r (n+r) :=
  (A.fromCols 1).submatrix id finSumFinEquiv.symm

theorem extendTU (tu : A.IsTotallyUnimodular) : (extend A).IsTotallyUnimodular :=
  tu.fromCols_one.submatrix _ _

def jointVar (p : Fin n → Law) (r : ℕ) (i : Fin (n+r)) : ℝ :=
  Sum.elim (fun j => (p j).variance) (fun _ => (1:ℝ)/12) (finSumFinEquiv.symm i)

theorem jointVar_nn (p : Fin n → Law) (r : ℕ) (i : Fin (n+r)) :
    0 ≤ jointVar p r i := by
  unfold jointVar
  cases finSumFinEquiv.symm i with
  | inl j => exact tsum_nonneg fun k => mul_nonneg (sq_nonneg _) ((p j).nonneg k)
  | inr => norm_num

theorem extendGram (A : Mat r n) (p : Fin n → Law) :
    gram (extend A) (jointVar p r) = S A p := by
  ext i j
  simp only [gram, S, Matrix.add_apply, Matrix.mul_apply,
    Matrix.transpose_apply]
  rw [← Equiv.sum_comp (finSumFinEquiv (m := n) (n := r)), Fintype.sum_sum_type]
  simp [jointVar, liftA, extend, Matrix.one_apply, Matrix.diagonal_apply,
    eq_comm]

theorem regularizedBases (tu : A.IsTotallyUnimodular) (p : Fin n → Law) :
    (S A p).det = ∑ s ∈ bases (extend A), ∏ i ∈ s, jointVar p r i := by
  rw [← extendGram, gramSum (extendTU tu)]
end Mass

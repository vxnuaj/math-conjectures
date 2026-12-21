import Ferrers.Index
import Ferrers.Density
open Matrix Module Finset
open scoped Classical
noncomputable section
namespace Ferrers
variable {I : Type} [Fintype I] [DecidableEq I] {V : I → Type}
 [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
 {R : Type} [Fintype R] [DecidableEq R] (b : Basis R ℤ (lattice V))

def face (w : ∀ i, V i → ℝ) (P : Rel V) (x : Point V) :=
  if P x then 0 else ∏ i, w i (x i)

theorem tree_expansion (w : ∀ i, V i → ℝ) (P : Rel V) :
    mass w P = (weigh (realify ℝ (coords b)) (face w P)).det := by
  rw [masked_binet,mass]
  refine sum_congr rfl fun T _ => ?_
  by_cases h : T.card = Fintype.card R
  · rw [if_pos h]
    let e : R ≃ T := Fintype.equivOfCardEq (by rw [Fintype.card_coe,h])
    rw [weigh_cut _ _ _ e]
    change _ = (realify ℝ (squareCols b e)).det ^ 2 * _
    rw [det_cast]
    by_cases ht : Tree T
    · rw [index_sq b e ht]
      by_cases good : ∀ x ∈ T, ¬P x
      · rw [if_pos ⟨ht,good⟩]
        exact congrArg _ (prod_congr rfl fun x hx => (if_neg (good x hx)).symm)
      · rw [if_neg (fun a => good a.2)]
        push Not at good
        obtain ⟨x,hx,bad⟩ := good
        rw [prod_eq_zero hx (by simp [face,bad]),mul_zero]
    · rw [if_neg (fun a => ht a.1)]
      have hz := not_ne_iff.mp (mt (tree_iff b e).mpr ht)
      simp [hz]
  · rw [if_neg h, if_neg (fun a => h (size_tree b a.1))]

def amplitude (p : Law V) (x : Point V) := ∏ i, Real.sqrt (p.p i (x i))

def scaled (p : Law V) := realify ℝ (coords b) * diagonal (amplitude p)

def select (P : Rel V) : Matrix (Point V) (Point V) ℝ :=
  diagonal fun x => if P x then 0 else 1

variable [∀ i, Nonempty (V i)]

theorem mass_det (w : ∀ i, V i → ℝ) (hw : ∀ i a, 0 < w i a) (P : Rel V) :
    mass w P = (∏ i, ∑ a, w i a) ^ Fintype.card R *
      (scaled b (normal w hw) * select P * (scaled b (normal w hw))ᵀ).det := by
  let p := normal w hw
  let c := ∏ i, ∑ a, w i a
  have hf : diagonal (face w P) =
      c • (diagonal (amplitude p) * select P * diagonal (amplitude p)) := by
    unfold select
    rw [diagonal_mul_diagonal,diagonal_mul_diagonal]
    ext x y
    by_cases ne : x = y
    · subst y
      simp only [Matrix.smul_apply,smul_eq_mul,diagonal_apply_eq,face]
      by_cases h : P x
      · simp [h]
      simp only [if_neg h,mul_one,← sq,amplitude,← prod_pow]
      unfold c
      rw [← prod_mul_distrib]
      refine prod_congr rfl fun i _ => ?_
      rw [Real.sq_sqrt (p.pos i _).le]
      exact (mul_div_cancel₀ _ (sum_pos (fun a _ => hw i a) univ_nonempty).ne').symm
    · simp [ne]
  rw [tree_expansion b, weigh, hf, Matrix.smul_mul, Matrix.mul_smul,det_smul]
  simp only [scaled,transpose_mul,diagonal_transpose,Matrix.mul_assoc,p,c]

omit [∀ i, Nonempty (V i)] in
theorem scaled_surjective (p : Law V) : Function.Surjective (scaled b p).mulVec := by
  obtain ⟨C,hc⟩ := section_cast b ℝ
  have hd : diagonal (amplitude p) * diagonal (fun x => (amplitude p x)⁻¹) = 1 := by
    rw [diagonal_mul_diagonal]
    have pos (x : Point V) : 0 < amplitude p x :=
      prod_pos fun i _ => Real.sqrt_pos.mpr (p.pos i _)
    rw [← diagonal_one (n := Point V) (α := ℝ)]
    congr 1
    funext x
    exact mul_inv_cancel₀ (pos x).ne'
  intro x
  refine ⟨(diagonal (fun y => (amplitude p y)⁻¹) * C) *ᵥ x, ?_⟩
  rw [mulVec_mulVec,scaled, ← Matrix.mul_assoc, Matrix.mul_assoc (realify ℝ (coords b)) _ _,hd,
    Matrix.mul_one,hc,one_mulVec]
end Ferrers

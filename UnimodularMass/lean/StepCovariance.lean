import InverseForms
import InfoBasic
noncomputable section
open Finset Real Matrix
open scoped Matrix
namespace Mass.Bridge
variable {n : ℕ} {α : Type} {B : Finset α} {p : α → ℝ} {X : α → Param n}

/-- One centered, bounded draw, with no hypothesis on dependence between coordinates. -/
structure Draw (B : Finset α) (p : α → ℝ) (X : α → Param n) : Prop where
  law : OnSet B p
  zero : ∑ i ∈ B, p i • X i = 0
  bound : ∀ i ∈ B, len (X i) ≤ n

def cov (B : Finset α) (p : α → ℝ) (X : α → Param n) : Sq n :=
  ∑ a ∈ B, p a • vecMulVec (X a) (X a)

def loadings (B : Finset α) (p : α → ℝ) (X : α → Param n) : Matrix (Fin n) B ℝ :=
  Matrix.of fun i a => √(p a) * X a i

theorem gram (d : Draw B p X) : cov B p X = loadings B p X * (loadings B p X)ᵀ := by
  ext i j
  rw [cov,Matrix.sum_apply,Matrix.mul_apply,← sum_attach]
  refine sum_congr rfl fun a _ => ?_
  simp only [Matrix.smul_apply,smul_eq_mul,vecMulVec_apply,loadings,of_apply,transpose_apply]
  rw [mul_mul_mul_comm,← sq,sq_sqrt (d.law.nn _)]

theorem covPSD (d : Draw B p X) : (cov B p X).PosSemidef := by
  rw [gram d]
  simpa using posSemidef_self_mul_conjTranspose (loadings B p X)

theorem covAction (B : Finset α) (p : α → ℝ) (X : α → Param n) (x : Param n) :
    cov B p X *ᵥ x = ∑ a ∈ B, (p a * (x ⬝ᵥ X a)) • X a := by
  rw [cov,sum_mulVec]
  refine sum_congr rfl fun a _ => ?_
  rw [smul_mulVec,vecMulVec_mulVec,dotProduct_comm x,mul_smul]
  ext i
  simp [mul_comm]

theorem covQuad (B : Finset α) (p : α → ℝ) (X : α → Param n) (x : Param n) :
    quad (cov B p X) x = ∑ a ∈ B, p a * (x ⬝ᵥ X a)^2 := by
  rw [quad,covAction,dotProduct_sum]
  simp only [dotProduct_smul,smul_eq_mul,sq,mul_assoc]

theorem boundedCov (d : Draw B p X) (x : Param n) : quad (cov B p X) x ≤ n * len x := by
  rw [covQuad]
  calc
    _ ≤ ∑ i ∈ B, p i * (len x * n) := sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_left ((cauchy _ _).trans
        (mul_le_mul_of_nonneg_left (d.bound _ hi) (lenNN _))) (d.law.nn _)
    _ = _ := by rw [← sum_mul,d.law.norm,one_mul,mul_comm]

theorem rankTrace (V : Sq n) (x : Param n) : (V * vecMulVec x x).trace = quad V x := by
  rw [Matrix.mul_vecMulVec,trace_vecMulVec,quad,dotProduct_comm]

theorem covTrace (B : Finset α) (p : α → ℝ) (X : α → Param n) (V : Sq n) :
    (V * cov B p X).trace = ∑ i ∈ B, p i * quad V (X i) := by
  rw [cov,Matrix.mul_sum,Matrix.trace_sum]
  simp only [Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul,rankTrace]

theorem traceBound (d : Draw B p X) : (cov B p X).trace ≤ n := by
  rw [← Matrix.one_mul (cov B p X),covTrace]
  simp only [quad,one_mulVec]
  calc
    _ ≤ ∑ i ∈ B, p i * n := sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (d.bound _ hi) (d.law.nn _)
    _ = _ := by rw [← sum_mul,d.law.norm,one_mul]
end Mass.Bridge

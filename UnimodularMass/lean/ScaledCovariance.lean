import ConditionalGaussian

noncomputable section
open Matrix Finset Real
open scoped Matrix
namespace Mass.Bisection
variable {n r : ℕ} {p : Fin n → Law} {l u : Vec n} {A : Mat r n} {b : Vec r}
  {t : Vec n} {a : Param n}

/-- The regularizer is independent of the scale of the covariance. -/
def matrix (A : Mat r n) (v : Param n) :=
  gram A v + diagonal (fun _ : Fin r => (1:ℝ)/12)

theorem scaled (A : Mat r n) (p : Fin n → Law) (s : ℝ) :
    matrix A (fun i => s * (p i).variance) =
    s • gram A (fun i => (p i).variance) + ((1:ℝ)/12) • (1 : Sq r) := by
  have e : diagonal (fun i => s * (p i).variance) =
      s • diagonal (fun i => (p i).variance) := by
    ext i j
    by_cases h : i = j <;> simp [h]
  have f : diagonal (fun _ : Fin r => (1:ℝ)/12) = ((1:ℝ)/12) • (1 : Sq r) := by
    ext i j
    by_cases h : i = j <;> simp [h]
  rw [matrix,gram,gram,e,f,Matrix.mul_smul,Matrix.smul_mul]

theorem pd (A : Mat r n) {v : Param n} (vn : ∀ i, 0 ≤ v i) : (matrix A v).PosDef := by
  have e : (diagonal v).PosSemidef := PosSemidef.diagonal vn
  have d : (diagonal (fun _ : Fin r => (1:ℝ)/12)).PosDef :=
    PosDef.diagonal fun _ => by norm_num
  simpa [matrix,gram] using d.posSemidef_add (e.mul_mul_conjTranspose_same (liftA A))

theorem trace (A : Mat r n) {v : Param n} (vn : ∀ i, 0 ≤ v i) :
    ∑ i, pull A (matrix A v)⁻¹ i i * v i = (r:ℝ) - ((matrix A v)⁻¹).trace / 12 := by
  let M := (matrix A v)⁻¹
  have e : M * matrix A v = 1 :=
    nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (pd A vn).det_pos.ne')
  have eq := congrArg Matrix.trace e
  rw [matrix,gram,Matrix.mul_add,trace_add,trace_mul_cycle',← Matrix.mul_assoc,← Matrix.mul_assoc,
    trace_one,Fintype.card_fin] at eq
  simp only [Matrix.trace,diag_apply,Matrix.mul_diagonal,← sum_mul] at eq
  change ∑ i, pull A M i i * v i = (r:ℝ) - M.trace / 12
  unfold pull Matrix.trace
  simp only [diag_apply]
  linarith

theorem energyBound {v : Param n} (vn : ∀ i, 0 ≤ v i)
    (mom : ∀ i, ∑ q ∈ halves A l u b, delta q i ^ 2 * W p a q ≤
        v i * ∑ q ∈ halves A l u b, W p a q) :
    ∑ q ∈ halves A l u b, energy A (matrix A v) q * W p a q ≤
      r * ∑ q ∈ halves A l u b, W p a q := by
  simp only [energy,pullQuad,add_mul,sum_add_distrib,meanEnergy,← mul_sum]
  refine le_trans (add_le_add_left (sum_le_sum (fun i _ =>
    mul_le_mul_of_nonneg_left (mom i) (pullNN A (pd A vn).inv i))) _) ?_
  simp only [← mul_assoc,← sum_mul,trace A vn]
  exact le_of_eq (by ring)

theorem bound (h : SupportBox p l u) (tu : A.IsTotallyUnimodular) (hb : Central A p b)
    {v : Param n} (vn : ∀ i, 0 ≤ v i)
    (mom : ∀ i, ∑ q ∈ halves A l u b, delta q i ^ 2 * W p a q ≤
        v i * ∑ q ∈ halves A l u b, W p a q) :
    entropy h A b a ≤ log ((2*π*exp 1) • matrix A v).det / 2 :=
  (entropyBound h tu hb (pd A vn) (energyBound vn mom)).trans_eq (detCost (pd A vn))

end Mass.Bisection

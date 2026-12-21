import Jensen
noncomputable section
open Finset Real Matrix
open scoped Matrix
namespace Mass.Bridge

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
theorem expandOne {f : ι → ℝ} (nn : ∀ i, 0 ≤ f i) (S : Finset ι) :
    1 + ∑ i ∈ S, f i ≤ ∏ i ∈ S, (1+f i) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [sum_insert hi,prod_insert hi]
    have a := sum_nonneg (s := S) fun j _ => nn j
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih (by linarith [nn i]))
    nlinarith [mul_nonneg (nn i) a]

theorem detLower {G : Matrix ι ι ℝ} (hg : G.PosSemidef) :
    1 + G.trace ≤ (1+G).det := by
  let D := diagonal (hg.isHermitian.eigenvalues : ι → ℝ)
  let U := hg.isHermitian.eigenvectorUnitary
  have d : G = (U.val * D) * star U.val := by
    simpa [D,U,Unitary.conjStarAlgAut_apply] using hg.isHermitian.spectral_theorem
  have detEq : (1+G).det = (1+D).det := by
    rw [d,det_one_add_mul_comm,← Matrix.mul_assoc,Unitary.coe_star_mul_self,one_mul]
  have a : 1 + D = diagonal (fun i => 1 + hg.isHermitian.eigenvalues i) := by
    ext i j
    by_cases e : i = j <;> simp [D,e]
  rw [detEq,a,det_diagonal,hg.isHermitian.trace_eq_sum_eigenvalues]
  exact expandOne hg.eigenvalues_nonneg _

theorem volume {G : Matrix ι ι ℝ} (hg : G.PosDef) {r : ℝ} (hr : 0 < r)
    (ht : G.trace ≤ Fintype.card ι * r) : log G.det ≤ Fintype.card ι * log r := by
  have a (i) := hg.eigenvalues_pos i
  have e := sum_le_sum (s := univ) (fun i _ => log_le_sub_one_of_pos (div_pos (a i) hr))
  simp only [log_div (a _).ne' hr.ne',sum_sub_distrib,← sum_div,sum_const,card_univ,
    nsmul_eq_mul,mul_one] at e
  rw [hg.isHermitian.det_eq_prod_eigenvalues]
  rw [hg.isHermitian.trace_eq_sum_eigenvalues] at ht
  simp only [RCLike.ofReal_real_eq_id,id_eq] at ht ⊢
  rw [log_prod (fun i _ => (a i).ne')]
  linarith only [e,(div_le_iff₀ hr).mpr ht]

theorem logStep {V : Matrix ι ι ℝ} (hv : V.PosDef)
    {α : Type} [Fintype α] [DecidableEq α] (P : Matrix ι α ℝ)
    (small : (V⁻¹ * (P * Pᵀ)).trace ≤ 1) :
    (V⁻¹ * (P * Pᵀ)).trace ≤ 2 * (log (V + P * Pᵀ).det - log V.det) := by
  let G := Pᵀ * V⁻¹ * P
  have hg : G.PosSemidef := by simpa [G] using hv.inv.posSemidef.conjTranspose_mul_mul_same P
  have tr : (V⁻¹ * (P * Pᵀ)).trace = G.trace := by
    rw [← Matrix.mul_assoc,trace_mul_comm,← Matrix.mul_assoc]
  rw [tr] at small ⊢
  have l := hg.trace_nonneg
  have ld := detLower hg
  have p : 0 < (1+G).det := by linarith
  have eq : (V + P * Pᵀ).det = V.det * (1+G).det := by
    unfold G
    rw [Matrix.mul_assoc,det_one_add_mul_comm,Matrix.mul_assoc,← det_mul,Matrix.mul_add,
      Matrix.mul_one,← Matrix.mul_assoc,mul_nonsing_inv V (isUnit_iff_ne_zero.mpr hv.det_pos.ne'),one_mul]
  rw [eq,log_mul hv.det_pos.ne' p.ne',add_sub_cancel_left]
  have e := (one_sub_inv_le_log_of_pos (show 0 < 1 + G.trace by linarith)).trans
    (log_le_log (by linarith) ld)
  have a : G.trace ≤ 2 * (1 - (1 + G.trace)⁻¹) := by
    rw [← one_div, mul_sub,mul_one,mul_one_div]
    apply le_sub_iff_add_le.mpr
    rw [add_comm,← le_sub_iff_add_le, div_le_iff₀ (by linarith)]
    nlinarith
  linarith
end Mass.Bridge

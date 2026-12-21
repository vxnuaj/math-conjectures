import RootProducts
import Regularized
noncomputable section
open Finset Polynomial Filter
open scoped Polynomial Topology
namespace Mass.Stable

/-- Uniform comparison in fixed degree for polynomials omitting zero on a disk. -/
theorem diskBound {P : ℂ[X]} {δ : ℝ} (pos : 0 < δ)
    (hn : ∀ t : ℂ, ‖t‖ < δ → P.eval t ≠ 0) {h : ℕ} (hd : P.natDegree ≤ h) :
    ‖P.eval 1‖ ≤ (1+δ⁻¹)^h * ‖P.eval 0‖ := by
  obtain ⟨r,hr,e⟩ := rootProduct P
  have p : P ≠ 0 := by
    intro bad
    exact hn 0 (by simpa using pos) (by rw [bad,eval_zero])
  have ht (i) : δ ≤ ‖r i‖ := le_of_not_gt fun b =>
    hn _ b ((mem_roots p).mp (hr i))
  have h1 (i) : ‖1 - r i‖ ≤ (1+δ⁻¹)*‖0-r i‖ := by
    have w : 1 ≤ δ⁻¹ * ‖r i‖ := by
      simpa [pos.ne'] using mul_le_mul_of_nonneg_left (ht i) (inv_nonneg.mpr pos.le)
    rw [zero_sub,norm_neg,add_mul,one_mul]
    exact (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
  have h2 := prod_le_prod (s := univ) (fun i _ => norm_nonneg (1-r i)) (fun i _ => h1 i)
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin] at h2
  rw [e,e,norm_mul,norm_mul,norm_prod,norm_prod,mul_left_comm ((1+δ⁻¹)^h)]
  exact mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) hd)
    (prod_nonneg fun _ _ => norm_nonneg _))) (norm_nonneg _)

variable {ι α : Type}

def toI (z : ι → ℂ) (t : ℂ) (i : ι) := z i + t*(Complex.I - z i)

theorem disk [Fintype ι] {z : ι → ℂ} (hu : upper z) :
    ∃ δ > (0:ℝ), ∀ t : ℂ, ‖t‖ < δ → upper (toI z t) := by
  have e : ∀ᶠ t in 𝓝 (0 : ℂ), ∀ i, 0 < (toI z t i).im := by
    apply eventually_all.mpr
    intro i
    have c : Continuous (fun t => (toI z t i).im) := by unfold toI; fun_prop
    exact c.continuousAt.eventually (eventually_gt_nhds (by simpa [toI] using hu i))
  obtain ⟨d,hd,h⟩ := Metric.eventually_nhds_iff.mp e
  exact ⟨d,hd,fun t ht => h (by rwa [dist_zero_right])⟩

variable [Fintype ι] [DecidableEq ι] {S : Finset α} {D : α → ι → ℕ} {h : ℕ}

def linePoly (S : Finset α) (D : α → ι → ℕ) (w : α → ℂ) (j : ι) (z : ι → ℂ) : ℂ[X] :=
  ∑ x ∈ S, C (w x) * ∏ i ∈ univ.erase j, (C (z i)+X*C (Complex.I-z i))^D x i

theorem lineDegree (ht : total S D h) (w : α → ℂ) (j : ι) (z : ι → ℂ) :
    (linePoly S D w j z).natDegree ≤ h := by
  apply natDegree_sum_le_of_forall_le
  intro x hx
  refine (natDegree_C_mul_le _ _).trans ((natDegree_prod_le _ _).trans ?_)
  rw [← ht x hx]
  refine le_trans ?_ (sum_le_univ_sum_of_nonneg (s := univ.erase j) fun i => Nat.zero_le (D x i))
  apply sum_le_sum
  intro i hi
  rw [natDegree_pow]
  refine mul_le_of_le_one_right (Nat.zero_le _) ((natDegree_add_le _ _).trans (max_le ?_ ?_))
  · simp
  · exact natDegree_mul_le.trans (by simp)

theorem lineEval (S : Finset α) (D : α → ι → ℕ) (w : α → ℂ)
    (j : ι) (z : ι → ℂ) (k : ℕ) (s : ℝ) (t : ℂ) :
    (linePoly S D (fun x => w x * reg k s (X^(D x j))) j z).eval t =
      reg k s (uni S D w (toI z t) j) := by
  rw [regUni]
  simp only [linePoly,eval_finsetSum,eval_mul,eval_C,eval_prod,eval_pow,eval_add,eval_X,toI,rest]
  exact sum_congr rfl fun x hx => mul_right_comm _ _ _
end Mass.Stable

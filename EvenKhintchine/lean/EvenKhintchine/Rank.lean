import EvenKhintchine.Variance
import EvenKhintchine.Odd

noncomputable section
namespace EK.Hilbert
open Finset Real Cube Transition
variable {n m : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {v : Fin n → H} {M : Mixture n (Fin m)}

/-- All the coefficients are real multiples of a single unit vector. -/
def OnLine (v : Fin n → H) := ∃ (u : H) (a : Fin n → ℝ), ‖u‖ = 1 ∧ ∀ i, v i = a i • u

theorem Rel.rank_eq (h : Rel v M) :
    rankLoss v = M.mean (fun j => M.mean (fun k => angleLoss (M.a j) (M.a k))) := by
  rw [M.mean_angle,rankLoss]
  unfold Rel at h
  simp only [h]

theorem Rel.deficit_fourth (h : Rel v M) (hn : 0 < n) (hv : unit v) :
    deficit v = (3-2/n-momentH v 4)/2 := by
  rw [deficit,defect_as_sum hn (lengths v) hv,h.fourth,M.z_sq,rankLoss]
  unfold Rel at h
  simp only [h,real_inner_self_eq_norm_sq,lengths]
  ring

theorem Rel.decomposition (h : Rel v M) (hn : 0 < n) (hv : unit v) :
    deficit v = M.mean (fun j => defect (M.a j)) + M.variance/2 := by
  rw [h.deficit_fourth hn hv,h.fourth,M.var_formula]
  have hc (j) : avg (fun s => value (M.a j) s ^ 4) = 3 - 2*(defect (M.a j)+1/n) := by
    rw [avg_fourth,M.unit,defect_as_sum hn _ (M.unit j)]
    simp only [← pow_mul,show 2*2=(4:ℕ) by decide];ring
  change _ = _ + (M.mean (fun j => avg (fun s => value (M.a j) s ^ 4)) - _)/2
  simp only [hc,M.mean_sub,M.mean_add,M.mean_mul,M.mean_const]
  ring

theorem rank_sum (hv : unit v) :
    rankLoss v = ∑ i, ∑ j, (‖v i‖^2 * ‖v j‖^2 - inner ℝ (v i) (v j) ^ 2) := by
  unfold unit at hv
  rw [rankLoss]
  simp only [sum_sub_distrib,← mul_sum,hv,mul_one]

private theorem cs (v : Fin n → H) (i j : Fin n) :
    0 ≤ ‖v i‖^2 * ‖v j‖^2 - inner ℝ (v i) (v j)^2 := by
  rw [sub_nonneg,sq (inner ℝ _ _),← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq]
  exact real_inner_mul_inner_self_le _ _

theorem rank_nn (hv : unit v) : 0 ≤ rankLoss v := by
  rw [rank_sum hv];exact sum_nonneg fun i _ => sum_nonneg fun j _ => cs v i j

theorem rank_zero (hv : unit v) : rankLoss v = 0 ↔ OnLine v := by
  rw [rank_sum hv,sum_eq_zero_iff_of_nonneg (fun i _ => sum_nonneg fun j _ => cs v i j)]
  constructor
  · intro h
    obtain ⟨i,hi,h0⟩ := exists_ne_zero_of_sum_ne_zero
      (show (∑ i, ‖v i‖^2) ≠ 0 by rw [show (∑ i, ‖v i‖^2) = 1 from hv];norm_num)
    have hp : 0 < ‖v i‖ := lt_of_le_of_ne (norm_nonneg _)
      (by intro h';rw [← h'] at h0;norm_num at h0)
    let u := ‖v i‖⁻¹ • v i
    have hu : ‖u‖ = 1 := by
      unfold u
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),
        inv_mul_cancel₀ hp.ne']
    refine ⟨u,fun j => inner ℝ (v j) u,hu,fun j => ?_⟩
    have he := (sum_eq_zero_iff_of_nonneg (fun j _ => cs v i j)).mp (h i hi) j (mem_univ _)
    have he' : inner ℝ (v j) u ^ 2 = ‖v j‖^2 := by
      rw [real_inner_comm]
      unfold u;rw [real_inner_smul_left,mul_pow,inv_pow,← sub_eq_zero.mp he]
      field_simp
    apply eq_of_norm_sub_eq_zero
    apply sq_eq_zero_iff.mp
    rw [norm_sub_sq_real,real_inner_smul_right,norm_smul,hu,mul_one,Real.norm_eq_abs,sq_abs]
    linarith only [he']
  · rintro ⟨u,a,hu,ha⟩ i _
    apply sum_eq_zero
    intro j _
    rw [ha,ha,norm_smul,norm_smul,hu,mul_one,mul_one,Real.norm_eq_abs,Real.norm_eq_abs,
      sq_abs,sq_abs,real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq,hu]
    ring

theorem deficit_nn (hv : unit v) : 0 ≤ deficit v :=
  add_nonneg (rank_nn hv) (by unfold defect;positivity)

theorem deficit_zero (hv : unit v) : deficit v = 0 ↔ OnLine v ∧ IsFlat (lengths v) := by
  rw [deficit,add_eq_zero_iff_of_nonneg (rank_nn hv) (by unfold defect;positivity),
    rank_zero hv,defect_zero]

theorem OnLine.mass_eq (h : OnLine v) (p : ℝ) : momentH v p = moment (lengths v) p := by
  obtain ⟨u,a,hu,hv⟩ := h
  have h0 (i) : |a i| = lengths v i := by
    rw [lengths,hv,norm_smul,Real.norm_eq_abs,hu,mul_one]
  rw [← moment_moduli h0]
  apply avg_congr
  intro s
  have he : sample v s = value a s • u := by
    simp only [sample,value,hv,smul_smul,sum_smul,mul_comm (sign _)]
  rw [he,norm_smul,Real.norm_eq_abs,hu,mul_one]

end EK.Hilbert

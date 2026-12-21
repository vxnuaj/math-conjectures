import EvenKhintchine.Optimal
import EvenKhintchine.RadiusSharp

noncomputable section
namespace EK.Hilbert
open Finset Real Cube Filter Topology
variable {n m : ℕ} {p c : ℝ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {v : Fin n → H} {M : Mixture n (Fin m)}

def dimCap (n : ℕ) (p : ℝ) := (p/2)*(radius n)^(p/2-2)/2

theorem Rel.dim_comparison (h : Rel v M) (hn : 2 ≤ n) (hp : 2 < p) (hu : p ≤ 4) :
    momentH v p + (p-2)*(dimCap n p*(M.variance/2)) ≤ M.mean (fun j => moment (M.a j) p) := by
  have hh := M.jensen (radius_pos hn) ((best_multiplier hn _).mpr le_rfl) hp hu
  rw [h.mass_eq] at hh
  unfold Mixture.mean dimCap
  unfold curvature at hh
  linarith only [hh]

theorem transfer_dim (hn : 2 ≤ n) (hp : 2 < p) (hu : p ≤ 4) (hc : c ≤ dimCap n p)
    (h : ScalarBound n p c) : VectorBound H n p c := by
  intro v hv
  obtain ⟨m,M,hm⟩ := represent (by omega) v hv
  have h1 := M.mean_mono fun j => h (M.a j) (M.unit j)
  rw [M.mean_add,M.mean_mul,M.mean_mul,M.mean_const] at h1
  rw [hm.decomposition (by omega) hv]
  have h2 := hm.dim_comparison hn hp hu
  linarith only [h1,h2,mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc M.var_nn)
    (sub_nonneg.mpr hp.le)]

theorem Rel.dim_entropy (h : Rel v M) (hn : 2 ≤ n) :
    entropyH v + (1/(2*radius n))*(M.variance/2) ≤ M.mean (fun j => entropy (M.a j)) := by
  have hr := radius_pos hn
  have h1 := (hasDerivAt_id' (2:ℝ)).div_const 2
  have h2 := (h1.sub_const 2).const_rpow hr
  have hd := ((h1.mul h2).div_const 2).mul_const (M.variance/2)
  change HasDerivAt (fun x => dimCap n x * (M.variance/2)) _ 2 at hd
  have hf := (deriv_H v).add (((hasDerivAt_id' (2:ℝ)).sub_const 2).mul hd)
  simp only [sub_self,zero_mul,one_mul,add_zero] at hf
  have hg : HasDerivAt (fun p => M.mean (fun j => moment (M.a j) p))
      (M.mean (fun j => entropy (M.a j))) 2 :=
    HasDerivAt.fun_sum (u:=univ) fun j _ => (deriv_moment (M.a j)).const_mul (M.w j)
  have he : dimCap n 2 = 1/(2*radius n) := by
    rw [dimCap,show (2:ℝ)/2-2=(-1) by norm_num,rpow_neg_one];ring
  rw [he] at hf
  apply le_of_tendsto_of_tendsto hf.tendsto_slope_zero_right hg.tendsto_slope_zero_right
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with t ht hu
  change 0 < t at ht
  change t < 1 at hu
  have hh : (fun j => moment (M.a j) 2) = fun _ => (1:ℝ) :=
    funext fun j => (EK.second _).trans (M.unit j)
  simp only [smul_eq_mul,Pi.add_apply,Pi.mul_apply,sub_self,zero_mul,add_zero,h.second,hh,M.mean_const]
  exact mul_le_mul_of_nonneg_left
    (sub_le_sub (h.dim_comparison hn (by linarith) (by linarith)) le_rfl) (by positivity)

theorem log_transfer_dim (hn : 2 ≤ n) (hc : c ≤ 1/(2*radius n))
    (h : ScalarLog n c) : VectorLog H n c := by
  intro v hv
  obtain ⟨m,M,hm⟩ := represent (by omega) v hv
  have h1 := M.mean_mono fun j => h (M.a j) (M.unit j)
  rw [M.mean_add,M.mean_mul,M.mean_const] at h1
  rw [hm.decomposition (by omega) hv]
  linarith only [h1,hm.dim_entropy hn,mul_le_mul_of_nonneg_right hc M.var_nn]

end EK.Hilbert

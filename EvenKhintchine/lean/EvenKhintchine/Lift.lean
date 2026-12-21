import EvenKhintchine.Rank
import EvenKhintchine.Even

noncomputable section
namespace EK.Hilbert
open Finset Real Cube Filter Topology
variable {n m : ℕ} {p c : ℝ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {v : Fin n → H} {M : Mixture n (Fin m)}

/-- Any valid scalar coefficient in this range passes unchanged to Hilbert space. -/
def capacity (p : ℝ) := (p/2) * 5 ^ (p/2-2) / 2

theorem capacity_lower (hp : 2 < p) : 1/10 ≤ capacity p := by
  have h := rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 5)
    (show (-1:ℝ) ≤ p/2-2 by linarith)
  rw [rpow_neg_one] at h
  unfold capacity
  linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ p/2 by linarith),hp]

theorem curvature_cost (p : ℝ) : curvature 5 (p/2) = (p-2)*capacity p/2 := by
  unfold curvature capacity;ring

theorem Rel.comparison (h : Rel v M) (hp : 2 < p) (hu : p ≤ 4) :
    momentH v p + (p-2)*(capacity p*(M.variance/2)) ≤ M.mean (fun j => moment (M.a j) p) := by
  have hh := M.jensen (by norm_num : (0:ℝ) < 5) (fun h => h.product) hp hu
  rw [h.mass_eq,curvature_cost] at hh
  unfold Mixture.mean;linarith only [hh]

theorem Rel.basic (h : Rel v M) (hp : 2 < p) (hu : p ≤ 4) :
    momentH v p + (p-2)*(M.variance/20) ≤ M.mean (fun j => moment (M.a j) p) := by
  apply le_trans _ (h.comparison hp hu)
  have hh := mul_le_mul_of_nonneg_right (capacity_lower hp) M.var_nn
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (by linarith only [hh]) (sub_nonneg.mpr hp.le))

def ScalarBound (n : ℕ) (p c : ℝ) :=
  ∀ a : Fin n → ℝ, energy a = 1 → moment a p + (p-2)*(c*defect a) ≤ moment (flat n) p

def VectorBound (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] (n : ℕ) (p c : ℝ) :=
  ∀ v : Fin n → H, unit v → momentH v p + (p-2)*(c*deficit v) ≤ moment (flat n) p

theorem transfer (hn : 0 < n) (hp : 2 < p) (hu : p ≤ 4) (hc : c ≤ capacity p)
    (h : ScalarBound n p c) : VectorBound H n p c := by
  intro v hv
  obtain ⟨m,M,hm⟩ := represent hn v hv
  have h1 := M.mean_mono fun j => h (M.a j) (M.unit j)
  rw [M.mean_add,M.mean_mul,M.mean_mul,M.mean_const] at h1
  rw [hm.decomposition hn hv]
  have h2 := hm.comparison hp hu
  linarith only [h1,h2,mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc M.var_nn)
    (sub_nonneg.mpr hp.le)]

theorem stability (hn : 6 ≤ n) (he : Even n) (hp : 2 < p) (hu : p < 3) :
    VectorBound H n p (1/10000) := by
  apply transfer (by omega) hp (by linarith) (by linarith [capacity_lower hp])
  intro a ha
  linarith only [EK.stability hn he hp hu a ha]

theorem four_stability (hp : 2 < p) (hu : p < 4) : VectorBound H 4 p ((p-2)/480) := by
  apply transfer (by decide) hp hu.le (by linarith [capacity_lower hp])
  intro a ha
  linarith only [EK.four_stability hp hu a ha]

theorem deriv_H (v : Fin n → H) : HasDerivAt (momentH v) (entropyH v) 2 := by
  have h (s : Signs n) : HasDerivAt (fun p : ℝ => ‖sample v s‖ ^ p)
      (‖sample v s‖ ^ 2 * log ‖sample v s‖) 2 := by
    by_cases he : ‖sample v s‖ = 0
    · simp only [he,pow_two,zero_mul]
      apply (hasDerivAt_const (2:ℝ) (0:ℝ)).congr_of_eventuallyEq
      filter_upwards [lt_mem_nhds (show (0:ℝ) < 2 by norm_num)] with p hp
      exact Real.zero_rpow (ne_of_gt hp)
    · simpa [rpow_two, mul_comm] using
        HasDerivAt.const_rpow (lt_of_le_of_ne (norm_nonneg _) (Ne.symm he)) (hasDerivAt_id' (2:ℝ))
  exact (HasDerivAt.fun_sum (u := univ) (fun s _ => h s)).div_const _

theorem OnLine.entropy_eq (h : OnLine v) : entropyH v = entropy (lengths v) := by
  have he := deriv_H v
  rw [show momentH v = moment (lengths v) from funext h.mass_eq] at he
  exact he.unique (deriv_moment _)

theorem Rel.log_jensen (h : Rel v M) :
    entropyH v + M.variance/20 ≤ M.mean (fun j => entropy (M.a j)) := by
  have hd := (deriv_H v).add (((hasDerivAt_id' (2:ℝ)).sub_const 2).mul_const (M.variance/20))
  rw [one_mul] at hd
  have hd' : HasDerivAt (fun p => M.mean (fun j => moment (M.a j) p))
      (M.mean (fun j => entropy (M.a j))) 2 :=
    HasDerivAt.fun_sum (u:=univ) fun j _ => (deriv_moment (M.a j)).const_mul (M.w j)
  apply le_of_tendsto_of_tendsto hd.tendsto_slope_zero_right hd'.tendsto_slope_zero_right
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with t ht hu
  change 0 < t at ht
  change t < 1 at hu
  have hh : (fun j => moment (M.a j) 2) = fun _ => (1:ℝ) :=
    funext fun j => (EK.second _).trans (M.unit j)
  simp only [smul_eq_mul, Pi.add_apply, sub_self, zero_mul, add_zero, h.second,hh,M.mean_const]
  exact mul_le_mul_of_nonneg_left (sub_le_sub (h.basic (by linarith) (by linarith)) le_rfl)
    (by positivity)

theorem log_stability (hn : 6 ≤ n) (he : Even n) (hv : unit v) :
    entropyH v + deficit v/10000 ≤ entropy (flat n) := by
  obtain ⟨m,M,hm⟩ := represent (by omega) v hv
  have h1 := M.mean_mono (fun j => EK.logarithmic (by omega) he (M.a j) (M.unit j))
  simp only [if_pos hn,div_eq_mul_inv,M.mean_add,M.mean_mul',M.mean_const] at h1
  rw [hm.decomposition (by omega) hv]
  linarith only [h1,hm.log_jensen,M.var_nn]

end EK.Hilbert

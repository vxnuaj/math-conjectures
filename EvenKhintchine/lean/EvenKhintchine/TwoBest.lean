import EvenKhintchine.PairMajorant
import EvenKhintchine.Optimal
import EvenKhintchine.Saturation

noncomputable section
namespace EK.Pair
open Real Finset Cube Transition
variable {p d : ℝ}

theorem value_flat (hp : 2 < p) : moment (flat 2) p = (2:ℝ)^(p/2-1) := by
  have h (k : ℕ) : countTerm 2 p k = (((2:ℝ)-2*k)^2/2)^(p/2) := by
    unfold countTerm
    push_cast
    rw [show ((2:ℝ)-2*k)^2/2 = |((2:ℝ)-2*k)/√2|^2 by
      rw [sq_abs,div_pow,sq_sqrt (by positivity)],← rpow_natCast_mul (abs_nonneg _)]
    norm_num;ring_nf
  rw [binomial,rpow_sub_one (by norm_num : (2:ℝ) ≠ 0)]
  norm_num [sum_range_succ,h,Nat.choose,zero_rpow (by positivity : p/2 ≠ 0)]
  ring

theorem log_flat : entropy (flat 2) = log 2/2 := by
  have hh := (logarithmic_three (Fin.cons 0 (flat 2))
    (by simpa [Fin.sum_univ_succ] using flat_unit (n:=2) (by decide))).2
  rw [entropy_zero_cons] at hh
  refine hh.mpr fun i => ?_
  cases i using Fin.cases
  · simp
  right
  simp [flat,sq_sqrt]

theorem gain_lower (d : ℝ) : d*log 2 ≤ gain d := by
  rw [gain,rpow_def_of_pos (by norm_num)]
  linarith only [add_one_le_exp (log 2*d)]

theorem sharp_power {t : ℝ} (ht : 0 ≤ 1+t) (hu : 0 ≤ 1-t) (hd : 0 < d) (hv : d < 1) :
    ((1+t)^(1+d)+(1-t)^(1+d))/2 + gain d*(1-t^2) ≤ (2:ℝ)^d := by
  have h1 := majorant hd hv ht (by linarith)
  have h2 := majorant hd hv hu (by linarith)
  unfold model gain at *
  linarith only [h1,h2]

theorem axis_exact :
    defect (axis 1) = 1/2 ∧ entropy (axis 1) = 0 := by
  constructor
  · rw [defect,Fin.sum_univ_two,show axis 1 0=1 by simp [axis],show axis 1 1=0 by simp [axis]];norm_num
  have hh := deriv_moment (axis 1)
  rw [show moment (axis 1) = fun _ => 1 from funext (axis_moment 1)] at hh
  exact hh.unique (hasDerivAt_const _ _)

end EK.Pair

namespace EK.Hilbert
open Real Cube Finset Pair Transition
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {v : Fin 2 → H} {p c : ℝ}

def corr (v : Fin 2 → H) := 2*Inner.inner ℝ (v 0) (v 1)

theorem corr_eq (hv : unit v) :
    ‖v 0+v 1‖^2=1+corr v ∧ ‖v 0-v 1‖^2=1-corr v := by
  rw [unit,Fin.sum_univ_two] at hv
  rw [norm_add_sq_real,norm_sub_sq_real,corr]
  constructor <;> linarith

theorem corr_power (hv : unit v) (p : ℝ) :
    momentH v p = ((1+corr v)^(p/2)+(1-corr v)^(p/2))/2 := by
  have h (x : H) : (‖x‖^2)^(p/2)=‖x‖^p := by
    rw [← rpow_natCast_mul (norm_nonneg _)]
    norm_num;ring_nf
  rw [← (corr_eq hv).1,← (corr_eq hv).2,h,h,momentH,avg_step,avg_step]
  simp [avg,sample,Fin.sum_univ_two,sign,sub_eq_add_neg,
    show -v 0+v 1= -(v 0+ -v 1) by abel,show -v 0+ -v 1= -(v 0+v 1) by abel]
  rw [show v 1+ -v 0= -(v 0+ -v 1) by abel,show -v 1+ -v 0= -(v 0+v 1) by abel,norm_neg,norm_neg]
  ring

theorem corr_deficit (hv : unit v) : deficit v = (1-corr v^2)/2 := by
  obtain ⟨m,M,h⟩ := represent (by decide) v hv
  rw [h.deficit_fourth (by decide) hv,corr_power hv]
  norm_num
  ring

theorem two_exact (hv : unit v) (hp : 2 < p) (hu : p < 4) :
    momentH v p + 2*gain (p/2-1)*deficit v ≤ moment (flat 2) p := by
  have ht := (sq_nonneg _).trans_eq (corr_eq hv).1
  have ht' := (sq_nonneg _).trans_eq (corr_eq hv).2
  have hh := sharp_power (d:=p/2-1) ht ht' (by linarith) (by linarith)
  rw [show 1+(p/2-1)=p/2 by ring] at hh
  rw [corr_deficit hv,corr_power hv,value_flat hp]
  linarith only [hh]

theorem two_log_exact (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    VectorLog H 2 (log 2) := by
  intro v hv
  obtain ⟨m,M,h⟩ := represent (by decide) v hv
  have hd := (deriv_H v).add (((hasDerivAt_id' (2:ℝ)).sub_const 2).mul_const (log 2*deficit v))
  rw [one_mul] at hd
  apply le_of_tendsto_of_tendsto hd.tendsto_slope_zero_right (deriv_moment _).tendsto_slope_zero_right
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with t ht hu
  change 0 < t at ht
  change t < 1 at hu
  have h1 : (2+t-2)*(log 2*deficit v) ≤ 2*gain ((2+t)/2-1)*deficit v := by
    linarith only [mul_le_mul_of_nonneg_right (gain_lower ((2+t)/2-1)) (deficit_nn hv)]
  simp only [smul_eq_mul,Pi.add_apply,sub_self,zero_mul,add_zero,h.second,second,flat_unit
    (by decide : 0 < 2)]
  exact mul_le_mul_of_nonneg_left (sub_le_sub
    ((add_le_add le_rfl h1).trans (two_exact hv (by linarith) (by linarith))) le_rfl) (by positivity)

theorem best_two (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Nontrivial H]
    (hp : 2 < p) (hu : p < 4) (c : ℝ) :
    VectorBound H 2 p c ↔ (p-2)*c ≤ 2*gain (p/2-1) := by
  constructor
  · intro h
    have hh := restrict_scalar h (axis 1) (axis_unit 1)
    rw [axis_moment,axis_exact.1,value_flat hp] at hh
    unfold gain;linarith only [hh]
  · intro h v hv
    linarith only [two_exact hv hp hu,mul_le_mul_of_nonneg_right h (deficit_nn hv)]

theorem best_two_log (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Nontrivial H]
    (c : ℝ) : VectorLog H 2 c ↔ c ≤ log 2 := by
  constructor
  · intro h
    have hh := restrict_log h (axis 1) (axis_unit 1)
    rw [axis_exact.1,axis_exact.2,log_flat] at hh
    linarith only [hh]
  · intro h v hv
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right h (deficit_nn hv))).trans
      (two_log_exact H v hv)

end EK.Hilbert

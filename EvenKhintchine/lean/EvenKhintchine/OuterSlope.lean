import EvenKhintchine.FrontSlope

noncomputable section
namespace EK.Transition
open Real Set Filter Topology
variable {p q x : ℝ}

def atomSlope (k : ℕ) := -log (center k)*atom 3 k
def outerSlope := area * ∑' k, atomSlope k
def profile (p : ℝ) := log (A p) - log (outerLimit p)
def crossSlope := frontSlope / A 3 - outerSlope / outerLimit 3

theorem atom_lip (hp : 2 ≤ p) (hq : 2 ≤ q) (k : ℕ) :
    |atom p k-atom q k| ≤ |p-q| * (2*seriesDom k) := by
  have h1 := wt_lip hp hq (center_ge k)
  have h2 := h1.trans (mul_le_mul_of_nonneg_left (dom_le (center_lower k)) (abs_nonneg _))
  have h3 : |1-(-1:ℝ)^(k+1)| ≤ 2 := (abs_sub _ _).trans (by norm_num [abs_pow])
  rw [atom_eq,atom_eq,← sub_mul,abs_mul]
  exact (mul_le_mul h2 h3 (abs_nonneg _) (mul_nonneg (abs_nonneg _) (dom_nn _))).trans_eq (by ring)

theorem atom_deriv (k : ℕ) : HasDerivAt (fun p => atom p k) (atomSlope k) 3 := by
  have h1 : 0 < center k := zero_lt_one.trans_le (center_ge k)
  have hd := ((hasDerivAt_id' (3:ℝ)).const_sub (-1)).const_rpow h1
  simp only [atomSlope,atom_eq,Minor.wt]
  convert! hd.mul_const (1-(-1:ℝ)^(k+1)) using 1
  ring

theorem atom_slope_dom (hp : p ∈ Ico (2:ℝ) 3) (k : ℕ) :
    ‖slope (fun p => atom p k) 3 p‖ ≤ 2*seriesDom k := by
  rw [slope_def_field,norm_eq_abs,abs_div,div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hp.2.ne)),
    mul_comm _ |p-3|]
  exact atom_lip hp.1 (by norm_num) _

theorem atomSlope_sum : Summable atomSlope := by
  apply Summable.of_norm_bounded (dom_sum.mul_left 2)
  intro k
  exact le_of_tendsto ((atom_deriv k).tendsto_slope.mono_left (nhdsLT_le_nhdsNE _)).norm
    (up_to_three.mono fun _ hp => atom_slope_dom hp k)

theorem outer_deriv :
    HasDerivWithinAt outerLimit outerSlope (Iio 3) 3 := by
  have ht : HasDerivWithinAt (moving (blank 1).d) (∑' k, atomSlope k) (Iio 3) 3 := by
    rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)]
    have h := tendsto_tsum_of_dominated_convergence
      (f:=fun p k => slope (fun p => atom p k) 3 p) (g:=atomSlope)
      (dom_sum.mul_left 2) (fun k => (atom_deriv k).tendsto_slope.mono_left (nhdsLT_le_nhdsNE _))
      (up_to_three.mono fun _ hp k => atom_slope_dom hp k)
    apply h.congr'
    filter_upwards [up_to_three] with p hp
    simp only [slope_def_field]
    exact (((atom_sum (Ico_subset_Icc_self hp)).sub (atom_sum (by norm_num))).div_const _).tsum_eq
  exact ht.const_mul area

theorem outerSlope_bound : outerSlope ≤ -log π * outerLimit 3 := by
  rw [outerLimit,mul_left_comm _ area]
  apply mul_le_mul_of_nonneg_left _ area_pos.le
  refine hasSum_le (fun k => ?_) atomSlope_sum.hasSum
    ((atom_sum (by norm_num)).mul_left _)
  have hc : π ≤ center k := by unfold center;push_cast;nlinarith [Nat.cast_nonneg (α:=ℝ) k,pi_pos]
  have h : 0 ≤ atom 3 k :=
    mul_nonneg (wt_range (by norm_num) (center_ge k)).1 (peak_range _ _).1
  exact mul_le_mul_of_nonneg_right (neg_le_neg (log_le_log pi_pos hc)) h

theorem profile_three : profile 3 = log 2 := by
  have h := area_pos
  rw [profile,A3,outerLimit_three,← log_div (by positivity) (by positivity),
    show area/24/(area/48)=2 by field_simp;ring]

theorem profile_deriv : HasDerivWithinAt profile crossSlope (Iio 3) 3 := by
  have h := area_pos
  exact (A_deriv.log (A_pos (by norm_num)).ne').sub
    (outer_deriv.log (by rw [outerLimit_three];positivity))

theorem crossSlope_lower : log π < crossSlope := by
  have h := area_pos
  have ho : 0 < outerLimit 3 := by rw [outerLimit_three];positivity
  have ht := (div_le_iff₀ ho).mpr outerSlope_bound
  unfold crossSlope
  linarith only [ht,div_pos frontSlope_pos (A_pos (p:=3) (by norm_num))]

end EK.Transition

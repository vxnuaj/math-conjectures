import EvenKhintchine.Ray

noncomputable section
namespace EK.Transition
open Real MeasureTheory Set Finset

def rate (m : ℕ) (p : ℝ) := (√m)^(3-p)
def signed (m : ℕ) : ℝ → ℝ := fun x => cos x ^ m

theorem signed_cont (m : ℕ) : Continuous (signed m) := by unfold signed;fun_prop
theorem signed_abs (m : ℕ) (x : ℝ) : |signed m x| ≤ 1 := by
  rw [signed,abs_pow];exact pow_le_one₀ (abs_nonneg _) (abs_cos_le_one _)

variable {m n : ℕ} {p : ℝ}

theorem flat_cf (hm : 0 < m) (x : ℝ) : cf (flat m) (√m*x) = signed m x := by
  have hs : 0 < √m := by positivity
  simp only [cf,flat,show 1/√m * (√m*x) = x by field_simp, prod_const,card_univ,Fintype.card_fin,
    signed]

theorem signed_even (hm : Even m) : signed m = power m 1 := by
  ext x;rw [signed,power,one_mul,hm.pow_abs]

theorem rate_bounds (hm : 0 < m) (hp : p ∈ Icc (2:ℝ) 3) :
    1 ≤ rate m p ∧ rate m p ≤ √m := by
  have hs : 1 ≤ √m := one_le_sqrt.mpr (by exact_mod_cast hm)
  exact ⟨one_le_rpow hs (sub_nonneg.mpr hp.2),
    (rpow_le_rpow_of_exponent_le hs (show 3-p ≤ 1 by linarith [hp.1])).trans_eq (rpow_one _)⟩

theorem rate_id (hm : 0 < m) (p : ℝ) : rate m p * √m * (√m)^p = (m:ℝ)^2 := by
  have hs : 0 < √m := by positivity
  rw [rate,mul_right_comm,← rpow_add hs,sub_add_cancel,show (3:ℝ) = ↑(3:ℕ) by norm_num,
    rpow_natCast,← pow_succ,show (3:ℕ)+1=2*2 by rfl,pow_mul,sq_sqrt (by positivity)]

theorem rate_log (hm : 0 < m) (p : ℝ) : log (rate m p) = (3-p)*log m/2 := by
  rw [rate,log_rpow (by positivity),log_sqrt (by positivity)];ring

namespace Pattern
variable (a : Pattern m)

def tail (j : ℕ) (p : ℝ) := outer m j p (signed m) - outer m j p a.P
def excess (j : ℕ) (p : ℝ) := outer m j p (power m 1) - outer m j p a.P
def score (p : ℝ) := a.H p + rate m p * a.excess 0 p
def model (a : Pattern m) (b : Fin n → ℝ) : Prop :=
  ∑ i, b i ^ 2 = 1 ∧ ∀ x : ℝ, cf b (√m*x) = a.P x

private theorem H_scale (hm : 0 < m) (p : ℝ) :
    a.H p = rate m p * √m *
      ∫ u in Ioc 0 (edge 0), weigh p (fun u => signed m u - a.P u) u := by
  have hs : 0 < √m := by positivity
  let f (x : ℝ) := x^(3-p) * a.core x
  let g := weigh p (fun u => signed m u - a.P u)
  have he : (fun u => f (√m*u)) =ᵐ[volume.restrict (Ioi 0)]
      fun u => rate m p * (Iic (edge 0)).indicator g u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    change 0 < u at hu
    have hh : √m*u/√m = u := by field_simp
    simp only [f,core,hh,edge,Nat.cast_zero,zero_mul,zero_add]
    by_cases hc : u ≤ π/2
    · rw [if_pos hc,indicator_of_mem (show u ∈ Set.Iic (π/2) from hc),mul_rpow hs.le hu.le]
      have ht : u^(3-p) = u^(-1-p)*u^4 := by
        rw [show u^4 = u^(↑(4:ℕ):ℝ) by rw [rpow_natCast], ← rpow_add hu]
        push_cast;ring_nf
      rw [ht]
      unfold g weigh Minor.wt rate signed
      field_simp
    · rw [if_neg hc,indicator_of_notMem (show u ∉ Iic (π/2) from hc),mul_zero,mul_zero]
  have hh := integral_congr_ae he
  rw [integral_comp_mul_left_Ioi f 0 hs,mul_zero,smul_eq_mul,integral_const_mul,
    integral_indicator measurableSet_Iic,Measure.restrict_restrict measurableSet_Iic,
    Set.inter_comm,Ioi_inter_Iic] at hh
  change (∫ x in Ioi 0, f x) = rate m p * √m * ∫ u in Ioc 0 (edge 0),g u
  field_simp at hh
  linarith only [hh]

theorem signed_score (hm : 0 < m) {b : Fin n → ℝ} (hb : a.model b)
    (hp : 2 < p) (hq : p < 3) :
    a.H p + rate m p * a.tail 0 p =
      (m:ℝ)^2 * constant p * (moment (flat m) p - moment b p) := by
  have hs : 0 < √m := by positivity
  obtain ⟨hi,he⟩ := dilated_signed (flat_unit hm) hb.1 hp hq hs
  simp only [flat_cf hm,hb.2] at hi he
  have hu := (zero_le_one.trans (edge_one 0))
  have ht : Ioi (edge 0) ⊆ Ioi (0:ℝ) := Ioi_subset_Ioi hu
  have h := setIntegral_union (Ioc_disjoint_Ioi_same (a:=(0:ℝ)) (b:=edge 0)) measurableSet_Ioi
    (hi.mono_set Ioc_subset_Ioi_self) (hi.mono_set ht)
  rw [Ioc_union_Ioi_eq_Ioi hu,he] at h
  rw [a.H_scale hm,tail,← outer_sub m 0 (show 0 < p by linarith)
    (signed_cont m).measurable a.P_cont.measurable (signed_abs m) a.P_abs,outer,ray,
    ← mul_assoc (rate m p),← mul_add]
  unfold weigh
  rw [← h,← rate_id hm p]
  ring

theorem tail_eq (hm : Even m) (p : ℝ) (j : ℕ) : a.tail j p = a.excess j p := by
  rw [tail,signed_even hm,excess]
end Pattern
end EK.Transition

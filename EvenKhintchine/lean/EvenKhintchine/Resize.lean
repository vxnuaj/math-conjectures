import EvenKhintchine.Costs

noncomputable section
namespace EK.Transition
open Real Finset MeasureTheory
variable {m n : ℕ}

theorem Pattern.zero (a : Pattern m) (h : a.w = 0) : a.P = signed m := by
  have hd (i : Fin m) : a.d i = 0 := by nlinarith [a.w_i i]
  have he : a.e = 0 := by nlinarith [a.w_e]
  ext u
  simp [Pattern.P,signed,hd,he]

theorem Pattern.w_eq (a : Pattern m) {b : Fin n → ℝ} (ha : a.model b)
    (h : a.w = 0) (hm : 0 < m) {p : ℝ} (hp : 2 < p) (hq : p < 3) :
    moment b p = moment (flat m) p := by
  have hh := (dilated_signed (flat_unit hm) ha.1 hp hq (by positivity : 0 < √m)).2
  simp only [flat_cf hm,ha.2,a.zero h,sub_self,mul_zero,integral_zero] at hh
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hh.symm).resolve_left (mul_ne_zero
    (rpow_pos_of_pos (by positivity : 0 < √m) p).ne' (constant_pos hp hq).ne'))).symm

theorem sqrt_step (m : ℕ) :
    (√m - √(m+1:ℕ))^2 ≤ 1/(↑(m+1:ℕ):ℝ) := by
  have hm := sqrt_le_sqrt (Nat.cast_le (α:=ℝ) |>.mpr (Nat.le_succ m))
  have he : (√(m+1:ℕ)-√m)*(√(m+1:ℕ)+√m) = 1 := by
    rw [mul_comm,← sq_sub_sq,sq_sqrt (by positivity),sq_sqrt (by positivity)]
    push_cast;ring
  have hl : (√(m+1:ℕ)-√m)*√(m+1:ℕ) ≤ 1 := by
    linarith only [he,mul_nonneg (sub_nonneg.mpr hm) (sqrt_nonneg (m:ℝ))]
  have hh := pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr hm) (sqrt_nonneg _)) hl 2
  rw [mul_pow,sq_sqrt (by positivity),one_pow] at hh
  rw [sub_sq_comm,le_div_iff₀ (by positivity)]
  exact hh

namespace Config
variable (x : Config m)
def Jcost (j : Fin (m+1)) := deletedCost (offset x.v) j

theorem J_nn (j : Fin (m+1)) : 0 ≤ x.Jcost j := by unfold Jcost deletedCost;positivity

theorem J_small (j : Fin (m+1)) : |x.full.w-1| ≤ x.Jcost j + 2*√(x.Jcost j) := by
  have hh : (1+offset x.v j)^2 ≤ x.Jcost j := by
    have ht := single_le_sum (s:=univ)
      (f:=fun i => (offset x.v i + if i = j then (1:ℝ) else 0)^2)
      (fun i _ => sq_nonneg _) (mem_univ j)
    rw [if_pos rfl,add_comm] at ht
    exact ht
  have hs := sqrt_le_sqrt hh
  rw [sqrt_sq_eq_abs] at hs
  have he : x.Jcost j = x.full.w - 1 + 2*(1+offset x.v j) := by
    rw [Jcost,deleted_identity,full_w]
  exact abs_le.mpr ⟨by linarith [(abs_le.mp hs).2,x.J_nn j],
    by linarith [(abs_le.mp hs).1]⟩

theorem near_w_id (j : Fin (m+1)) :
    (x.near j).w = ∑ i, (√m*|x.v i| - if i=j then (0:ℝ) else 1)^2 := by
  rw [Fin.sum_univ_succAbove _ j]
  simp [Pattern.w,near,mass,Fin.succAbove_ne,add_comm]

theorem near_w (j : Fin (m+1)) :
    (x.near j).w ≤ 2*x.Jcost j + 2/(↑(m+1:ℕ):ℝ) := by
  rw [x.near_w_id j]
  let n := (m+1:ℕ)
  have hi (i : Fin n) :
      (√m*|x.v i| - if i=j then (0:ℝ) else 1)^2 ≤
      2*(offset x.v i + if i=j then (1:ℝ) else 0)^2 + 2*(√m-√n)^2*x.v i^2 := by
    have ht := sq_nonneg (√m*|x.v i| + (if i=j then (0:ℝ) else 1) - 2*√n*|x.v i|)
    rw [← sq_abs (x.v i)]
    by_cases h : i=j
    · simp only [if_pos h,offset] at ht ⊢
      unfold n at *
      linarith only [ht]
    · simp only [if_neg h,offset] at ht ⊢
      unfold n at *
      linarith only [ht]
  have hh := sum_le_sum (s:=univ) (fun i _ => hi i)
  rw [sum_add_distrib,← mul_sum,← mul_sum,x.unit,mul_one] at hh
  exact hh.trans (add_le_add le_rfl (by
    rw [← mul_one_div];exact mul_le_mul_of_nonneg_left (sqrt_step m) (by norm_num)))
end Config
end EK.Transition

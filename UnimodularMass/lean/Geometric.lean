import WorstGrowth
noncomputable section
open Finset Real Matrix Filter
open scoped Topology Matrix
namespace Mass.Rays

def geo (t : ℝ) (k : ℕ) := (t/(1+t))^k / (1+t)
def g (t : ℝ) := (1+t)*log (1+t) - t*log t

theorem geoRatio {t : ℝ} (ht : 0 ≤ t) : 0 ≤ t/(1+t) ∧ ‖t/(1+t)‖ < 1 := by
  have nn : 0 ≤ t/(1+t) := by positivity
  rw [Real.norm_eq_abs,abs_of_nonneg nn]
  exact ⟨nn,(div_lt_one (by positivity)).mpr (by linarith)⟩

theorem geoSum {t : ℝ} (ht : 0 ≤ t) : HasSum (geo t) 1 := by
  obtain ⟨a,b⟩ := geoRatio ht
  rw [Real.norm_eq_abs,abs_of_nonneg a] at b
  have e := (hasSum_geometric_of_lt_one a b).div_const (1+t)
  have d : 1 - t/(1+t) = (1+t)⁻¹ := by field_simp; ring
  rw [d,inv_inv,div_self (by positivity)] at e
  exact e

theorem geoMean {t : ℝ} (ht : 0 ≤ t) : HasSum (fun k : ℕ => (k:ℝ) * geo t k) t := by
  have e := (hasSum_coe_mul_geometric_of_norm_lt_one (geoRatio ht).2).div_const (1+t)
  have d : 1 - t/(1+t) = (1+t)⁻¹ := by field_simp; ring
  rw [d,show t / (1+t) / ((1+t)⁻¹)^2 / (1+t) = t by field_simp] at e
  simpa only [geo,mul_div_assoc] using e

theorem geoSecond {t : ℝ} (ht : 0 ≤ t) :
    HasSum (fun k : ℕ => (k:ℝ)^2 * geo t k) (t * (1+2*t)) := by
  let f (k : ℕ) := (k:ℝ)^2 * geo t k
  have s : Summable f := by
    simpa only [f,geo,mul_div_assoc] using
      (summable_pow_mul_geometric_of_norm_lt_one 2 (geoRatio ht).2).div_const (1+t)
  have shifted := ((s.hasSum.add ((geoMean ht).mul_left 2)).add (geoSum ht)).mul_left (t/(1+t))
  let S := ∑' k, f k
  have d : HasSum (fun k => f (k+1)) (t/(1+t)*(S+2*t+1)) := by
    convert shifted using 1 <;> try rfl
    funext k
    simp only [f,geo,Nat.cast_add,Nat.cast_one,pow_succ]
    ring
  have e := s.hasSum.unique ((hasSum_nat_add_iff 1).mp d)
  simp only [sum_range_one,f,Nat.cast_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow,zero_mul,add_zero] at e
  change S = t/(1+t)*(S+2*t+1) at e
  have eq : S = t*(1+2*t) := by field_simp at e; linarith
  rw [← eq]; exact s.hasSum

theorem geoLog {t : ℝ} (ht : 0 ≤ t) (k : ℕ) (nz : geo t k ≠ 0) :
    log (geo t k) = log (t/(1+t))*((k:ℝ)-t) - g t := by
  rcases ht.eq_or_lt with rfl|h
  · cases k with
    | zero => norm_num [geo,g]
    | succ k => simp [geo] at nz
  rw [geo,log_div (by positivity) (by positivity),log_pow,log_div h.ne' (by positivity),g]
  ring

theorem geoEntropy {t : ℝ} (ht : 0 ≤ t) :
    HasSum (fun k => negMulLog (geo t k)) (g t) := by
  have a := ((geoSum ht).mul_left (g t)).sub
    (((geoMean ht).sub ((geoSum ht).mul_left t)).mul_left (log (t/(1+t))))
  rw [mul_one,mul_one,sub_self,mul_zero,sub_zero] at a
  convert a using 1 <;> try rfl
  funext k
  by_cases h : geo t k = 0
  · simp [h]
  rw [negMulLog,geoLog ht _ h]
  ring

end Mass.Rays
